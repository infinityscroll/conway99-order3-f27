#!/usr/bin/env python3
"""Fail-closed verifier for the Conway-99 f=27 order-three certificate bundle.

The default (fast) audit verifies the exact U-orbit enumeration, all stored
hashes and verification logs, byte-identical regeneration of the aggregate
and final graph CNFs, and the complete SAT-control assignment.  With
``--fresh-proofs`` it additionally decompresses and replays every DRAT proof
one at a time, keeping peak temporary disk use small.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from audit_f27_u_orbit_reduction import (
    FEASIBLE,
    INFEASIBLE_6,
    exact_orbits,
    replay_candidate,
)
from f27_3p3_exact_graph_cnf import build as build_graph
from f27_type_edge_cnf import build as build_type_edge


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TYPE_CASES = (
    "000000000",
    "000000001",
    "000001001",
    "000001100",
    "001100010",
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def uncompressed_sha256(path: Path) -> str:
    digest = hashlib.sha256()
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def materialize(path: Path, destination: Path) -> None:
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as source, destination.open("wb") as target:
        for chunk in iter(lambda: source.read(1 << 20), b""):
            target.write(chunk)


def verify_sha_manifest(bundle: Path) -> None:
    manifest = bundle / "SHA256SUMS.txt"
    seen: set[str] = set()
    for line_number, line in enumerate(manifest.read_text().splitlines(), 1):
        if not line.strip():
            continue
        pieces = line.split(maxsplit=1)
        if len(pieces) != 2:
            raise RuntimeError(f"malformed SHA256SUMS line {line_number}")
        expected, relative = pieces
        relative = relative.lstrip(" *")
        path = bundle / relative
        if not path.is_file():
            raise RuntimeError(f"manifest file missing: {relative}")
        actual = sha256(path)
        if actual != expected:
            raise RuntimeError(f"compressed/file hash mismatch: {relative}")
        seen.add(relative)
    required = {
        *(f"f27edge_6_{mask}.{suffix}" for mask in TYPE_CASES
          for suffix in ("cnf.gz", "drat.gz", "json", "verify.log")),
        *(f"f27_3p3_unique.{suffix}" for suffix in
          ("cnf.gz", "drat.gz", "json", "verify.log")),
        *(f"f27_3p3_graph.{suffix}" for suffix in
          ("cnf.gz", "drat.gz", "json", "verify.log")),
        "f27edgecnf_3p3.json",
        "f27edgecnf_3p3.solver.log",
        "3p3_multiplicity_reference.json",
    }
    missing = required - seen
    if missing:
        raise RuntimeError(f"SHA256SUMS omits required artifacts: {sorted(missing)}")
    print(f"PASS_FILE_MANIFEST files={len(seen)}")


def write_cnf(cnf: object, path: Path) -> str:
    cnf.to_file(str(path))
    return sha256(path)


def check_metadata_formula(bundle: Path, stem: str, expected_sha: str) -> tuple[Path, Path]:
    metadata = json.loads((bundle / f"{stem}.json").read_text())
    if metadata["cnf_sha256"] != expected_sha:
        raise RuntimeError(f"metadata/regeneration mismatch for {stem}")
    cnf_path = bundle / f"{stem}.cnf.gz"
    proof_path = bundle / f"{stem}.drat.gz"
    if uncompressed_sha256(cnf_path) != expected_sha:
        raise RuntimeError(f"stored uncompressed CNF mismatch for {stem}")
    verify_log = bundle / f"{stem}.verify.log"
    if "s VERIFIED" not in verify_log.read_text(errors="replace"):
        raise RuntimeError(f"stored DRAT verification missing for {stem}")
    return cnf_path, proof_path


def check_orbits_and_gram_bundle(gram_bundle: Path) -> list[tuple[Path, Path, str]]:
    six = set(exact_orbits("6").values())
    three = set(exact_orbits("3+3").values())
    if six != set(INFEASIBLE_6) | set(FEASIBLE["6"]):
        raise RuntimeError(f"unexpected C6 PSD orbit ledger: {sorted(six)}")
    if three != set(FEASIBLE["3+3"]):
        raise RuntimeError(f"unexpected C3+C3 PSD orbit ledger: {sorted(three)}")
    proofs: list[tuple[Path, Path, str]] = []
    for mask in INFEASIBLE_6:
        stem = gram_bundle / f"mask{mask}"
        metadata = json.loads(stem.with_suffix(".json").read_text())
        cnf = stem.with_suffix(".cnf.gz")
        proof = stem.with_suffix(".drat.gz")
        if uncompressed_sha256(cnf) != metadata["cnf_sha256"]:
            raise RuntimeError(f"binary-Gram CNF hash mismatch: {mask}")
        if "s VERIFIED" not in stem.with_suffix(".drat-trim.log").read_text(errors="replace"):
            raise RuntimeError(f"binary-Gram stored proof not verified: {mask}")
        proofs.append((cnf, proof, f"gram-{mask}"))
    for kind, masks in FEASIBLE.items():
        for mask in masks:
            label = f"{kind.replace('+', 'p')}_{mask}"
            replay_candidate(gram_bundle / f"sat_{label}.candidate.json")
    print("PASS_U_ORBIT_AND_BINARY_GRAM_CHAIN psd_orbits=12 viable=6")
    return proofs


def parse_model(path: Path, variable_count: int) -> dict[int, bool]:
    assignment: dict[int, bool] = {}
    status = None
    for line in path.read_text(errors="replace").splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        if not line.startswith("v "):
            continue
        for token in line.split()[1:]:
            literal = int(token)
            if literal == 0:
                continue
            variable = abs(literal)
            value = literal > 0
            if variable in assignment and assignment[variable] != value:
                raise RuntimeError(f"contradictory SAT assignment for variable {variable}")
            assignment[variable] = value
    if status != "SATISFIABLE":
        raise RuntimeError(f"SAT-control status is {status!r}")
    missing = set(range(1, variable_count + 1)) - set(assignment)
    if missing:
        raise RuntimeError(f"SAT-control model omits {len(missing)} variables")
    return assignment


def integer_value(vpool: object, assignment: dict[int, bool], name: object, width: int) -> int:
    return sum((1 << bit) for bit in range(width)
               if assignment[vpool.id(("integer", name, bit))])


def replay_sat_control(bundle: Path, temp_dir: Path) -> None:
    cnf, vpool, metadata = build_type_edge((3, 3), "001010100")
    generated = temp_dir / "f27edgecnf_3p3.cnf"
    generated_sha = write_cnf(cnf, generated)
    stored_metadata = json.loads((bundle / "f27edgecnf_3p3.json").read_text())
    if generated_sha != stored_metadata["cnf_sha256"]:
        raise RuntimeError("base C3+C3 aggregate CNF does not regenerate byte-identically")
    assignment = parse_model(bundle / "f27edgecnf_3p3.solver.log", metadata["variables"])
    for index, clause in enumerate(cnf.clauses):
        if not any(assignment[abs(literal)] == (literal > 0) for literal in clause):
            raise RuntimeError(f"SAT-control model falsifies clause {index}")

    types = list(metadata["allowed_row_types"])
    rows = {r: tuple((r >> j) & 1 for j in range(6)) for r in types}
    pairs = [(r, s) for index, r in enumerate(types) for s in types[index:]
             if sum(a * b for a, b in zip(rows[r], rows[s])) <= 1]
    n = {r: integer_value(vpool, assignment, ("multiplicity", r), 5) for r in types}
    e = {pair: integer_value(vpool, assignment, ("type_edges", pair), 8) for pair in pairs}
    if sum(n.values()) != 27:
        raise RuntimeError("SAT-control vertex count replay failed")
    gram = metadata["gram"]
    for i in range(6):
        for j in range(6):
            actual = sum(n[r] * rows[r][i] * rows[r][j] for r in types)
            if actual != gram[i][j]:
                raise RuntimeError(f"SAT-control Gram replay failed at {(i, j)}")
    u = metadata["U"]
    for r in types:
        degree = 12 - sum(rows[r])
        actual_degree = 0
        for pair, count in e.items():
            a, b = pair
            actual_degree += count * (2 if a == b == r else int(a == r or b == r))
        if actual_degree != degree * n[r]:
            raise RuntimeError(f"SAT-control degree replay failed for type {r}")
        for column in range(6):
            demand = 6 - 3 * rows[r][column] - sum(
                rows[r][q] * u[q][column] for q in range(6)
            )
            actual = 0
            for pair, count in e.items():
                a, b = pair
                if a == b == r:
                    actual += 2 * count * rows[r][column]
                elif a == r:
                    actual += count * rows[b][column]
                elif b == r:
                    actual += count * rows[a][column]
            if actual != demand * n[r]:
                raise RuntimeError(f"SAT-control cross-incidence replay failed for {(r, column)}")
    reference = {int(k): int(v) for k, v in json.loads(
        (bundle / "3p3_multiplicity_reference.json").read_text()).items()}
    if {r: count for r, count in n.items() if count} != reference:
        raise RuntimeError("SAT-control multiplicities differ from certified reference")
    print("PASS_C3P3_SAT_CONTROL clauses_and_integer_equations")


def regenerate_unsat_formulas(bundle: Path, temp_dir: Path) -> list[tuple[Path, Path, str]]:
    proofs: list[tuple[Path, Path, str]] = []
    for mask in TYPE_CASES:
        cnf, _, _ = build_type_edge((6,), mask)
        generated = temp_dir / f"f27edge_6_{mask}.cnf"
        expected = write_cnf(cnf, generated)
        stored_cnf, stored_proof = check_metadata_formula(bundle, f"f27edge_6_{mask}", expected)
        proofs.append((stored_cnf, stored_proof, f"type-edge-{mask}"))
        print(f"PASS_REGENERATED_TYPE_EDGE mask={mask} sha256={expected}")

    # Regenerate the unique-multiplicity formula exactly, including its single
    # full-vector exclusion clause.
    unique, unique_pool, unique_meta = build_type_edge((3, 3), "001010100")
    reference = {int(k): int(v) for k, v in json.loads(
        (bundle / "3p3_multiplicity_reference.json").read_text()).items()}
    exclusion: list[int] = []
    for mask in unique_meta["allowed_row_types"]:
        count = reference.get(mask, 0)
        for bit in range(5):
            variable = unique_pool.id(("integer", ("multiplicity", mask), bit))
            exclusion.append(-variable if (count >> bit) & 1 else variable)
    unique.append(exclusion)
    generated_unique = temp_dir / "f27_3p3_unique.cnf"
    unique_sha = write_cnf(unique, generated_unique)
    unique_cnf, unique_proof = check_metadata_formula(bundle, "f27_3p3_unique", unique_sha)
    proofs.append((unique_cnf, unique_proof, "3p3-unique-multiplicity"))
    print(f"PASS_REGENERATED_UNIQUE_MULTIPLICITY sha256={unique_sha}")

    graph, _, _ = build_graph()
    generated_graph = temp_dir / "f27_3p3_graph.cnf"
    graph_sha = write_cnf(graph, generated_graph)
    graph_cnf, graph_proof = check_metadata_formula(bundle, "f27_3p3_graph", graph_sha)
    proofs.append((graph_cnf, graph_proof, "3p3-exact-graph"))
    print(f"PASS_REGENERATED_EXACT_GRAPH sha256={graph_sha}")
    return proofs


def replay_proof(drat_trim: Path, cnf: Path, proof: Path, label: str) -> None:
    with tempfile.TemporaryDirectory(prefix=f"f27-proof-{label}-") as raw_dir:
        raw = Path(raw_dir)
        raw_cnf = raw / "formula.cnf"
        raw_proof = raw / "proof.drat"
        materialize(cnf, raw_cnf)
        materialize(proof, raw_proof)
        completed = subprocess.run(
            [str(drat_trim), str(raw_cnf), str(raw_proof)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
    if completed.returncode != 0 or "s VERIFIED" not in completed.stdout:
        raise RuntimeError(f"fresh DRAT replay failed: {label}\n{completed.stdout[-4000:]}")
    print(f"PASS_FRESH_DRAT label={label}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--bundle",
        type=Path,
        default=ROOT / "artifacts" / "f27_type_edge_certificates",
    )
    parser.add_argument(
        "--gram-bundle",
        type=Path,
        default=ROOT / "artifacts" / "f27_binary_gram_certificates" / "canonical",
    )
    parser.add_argument("--fresh-proofs", action="store_true")
    parser.add_argument(
        "--drat-trim",
        type=Path,
        default=None,
        help="path to an independently obtained drat-trim executable",
    )
    args = parser.parse_args()
    verify_sha_manifest(args.bundle)
    proof_jobs = check_orbits_and_gram_bundle(args.gram_bundle)
    with tempfile.TemporaryDirectory(prefix="f27-regenerate-") as directory:
        temp_dir = Path(directory)
        replay_sat_control(args.bundle, temp_dir)
        proof_jobs.extend(regenerate_unsat_formulas(args.bundle, temp_dir))
    if args.fresh_proofs:
        if args.drat_trim is None:
            raise RuntimeError("--fresh-proofs requires --drat-trim PATH")
        if not args.drat_trim.is_file() or not os.access(args.drat_trim, os.X_OK):
            raise RuntimeError(f"drat-trim is not executable: {args.drat_trim}")
        for cnf, proof, label in proof_jobs:
            replay_proof(args.drat_trim, cnf, proof, label)
    print(f"PASS_F27_CERTIFICATE_BUNDLE fresh_proofs={args.fresh_proofs} proofs={len(proof_jobs)}")


if __name__ == "__main__":
    main()
