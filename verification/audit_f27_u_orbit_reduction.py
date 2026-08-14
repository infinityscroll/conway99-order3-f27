#!/usr/bin/env python3
"""Independent exact audit of the f=27 six-vertex U-support reduction."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import subprocess
import tempfile
from pathlib import Path


INFEASIBLE_6 = (
    "000000101",
    "000001101",
    "000100101",
    "000101001",
    "000101101",
    "001001101",
)
FEASIBLE = {
    "6": ("000000000", "000000001", "000001001", "000001100", "001100010"),
    "3+3": ("001010100",),
}


def cycles(kind: str) -> list[list[int]]:
    return [[0, 1, 2, 3, 4, 5]] if kind == "6" else [[0, 1, 2], [3, 4, 5]]


def factor(kind: str) -> set[tuple[int, int]]:
    result: set[tuple[int, int]] = set()
    for cycle in cycles(kind):
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            result.add(tuple(sorted((a, b))))
    return result


def optional_edges(kind: str) -> list[tuple[int, int]]:
    fixed = factor(kind)
    return [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in fixed]


def matrix(kind: str, mask: str) -> list[list[int]]:
    fixed = factor(kind)
    optional = optional_edges(kind)
    if len(mask) != 9 or any(bit not in "01" for bit in mask):
        raise ValueError(mask)
    u = [[0] * 6 for _ in range(6)]
    for i, j in fixed:
        u[i][j] = u[j][i] = 2
    for (i, j), bit in zip(optional, mask):
        if bit == "1":
            u[i][j] = u[j][i] = 1
    return u


def gram(u: list[list[int]]) -> list[list[int]]:
    return [[12 * int(i == j) + 6 - u[i][j] - sum(u[i][k] * u[k][j] for k in range(6))
             for j in range(6)] for i in range(6)]


def determinant(a: list[list[int]]) -> int:
    """Fraction-free exact determinant."""
    n = len(a)
    if n == 0:
        return 1
    b = [row[:] for row in a]
    sign = 1
    previous = 1
    for k in range(n - 1):
        pivot = next((r for r in range(k, n) if b[r][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            b[k], b[pivot] = b[pivot], b[k]
            sign = -sign
        value = b[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                b[i][j] = (b[i][j] * value - b[i][k] * b[k][j]) // previous
        previous = value
    return sign * b[-1][-1]


def is_psd(g: list[list[int]]) -> bool:
    # A real symmetric matrix is PSD iff every principal minor is nonnegative.
    for size in range(1, 7):
        for indices in itertools.combinations(range(6), size):
            minor = [[g[i][j] for j in indices] for i in indices]
            if determinant(minor) < 0:
                return False
    return True


def automorphisms(kind: str) -> list[tuple[int, ...]]:
    fixed = factor(kind)
    result = []
    for permutation in itertools.permutations(range(6)):
        image = {tuple(sorted((permutation[i], permutation[j]))) for i, j in fixed}
        if image == fixed:
            result.append(permutation)
    return result


def canonical(kind: str, mask: str) -> tuple[int, ...]:
    u = matrix(kind, mask)
    return min(tuple(u[p[i]][p[j]] for i in range(6) for j in range(i + 1, 6))
               for p in automorphisms(kind))


def exact_orbits(kind: str) -> dict[tuple[int, ...], str]:
    representatives: dict[tuple[int, ...], str] = {}
    for bits in itertools.product("01", repeat=9):
        mask = "".join(bits)
        g = gram(matrix(kind, mask))
        if any(value < 0 for row in g for value in row) or not is_psd(g):
            continue
        representatives.setdefault(canonical(kind, mask), mask)
    return representatives


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def replay_candidate(path: Path) -> None:
    payload = json.loads(path.read_text())
    counts = list(map(int, payload["binary_row_multiplicities"]))
    if len(counts) != 64 or any(value < 0 for value in counts) or sum(counts) != 27:
        raise RuntimeError(f"invalid multiplicities in {path}")
    target = payload["gram"]
    actual = [[sum(count for mask, count in enumerate(counts)
                   if ((mask >> i) & 1) and ((mask >> j) & 1))
               for j in range(6)] for i in range(6)]
    if actual != target:
        raise RuntimeError(f"candidate Gram replay failed: {path}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bundle", type=Path, default=Path("f27_binary_gram_certificates/canonical"))
    parser.add_argument("--verify-proofs", action="store_true")
    parser.add_argument("--drat-trim", type=Path)
    args = parser.parse_args()

    orbit_masks: dict[str, list[str]] = {}
    for kind, expected_count in (("6", 11), ("3+3", 1)):
        orbits = exact_orbits(kind)
        if len(orbits) != expected_count:
            raise RuntimeError(f"{kind}: expected {expected_count} exact PSD orbits, got {len(orbits)}")
        orbit_masks[kind] = sorted(orbits.values())
        print(f"PASS_EXACT_PSD_ORBIT_ENUMERATION kind={kind} orbits={len(orbits)} aut={len(automorphisms(kind))}")

    if set(orbit_masks["6"]) != set(INFEASIBLE_6) | set(FEASIBLE["6"]):
        raise RuntimeError(f"unexpected 6-cycle orbit representatives: {orbit_masks['6']}")
    if set(orbit_masks["3+3"]) != set(FEASIBLE["3+3"]):
        raise RuntimeError(f"unexpected 3+3 orbit representatives: {orbit_masks['3+3']}")

    for mask in INFEASIBLE_6:
        prefix = args.bundle / f"mask{mask}"
        metadata = json.loads(prefix.with_suffix(".json").read_text())
        cnf = prefix.with_suffix(".cnf")
        if not cnf.exists():
            cnf = prefix.with_suffix(".cnf.gz")
        proof = prefix.with_suffix(".drat")
        if not proof.exists():
            proof = prefix.with_suffix(".drat.gz")
        if metadata["cnf_sha256"] != uncompressed_sha256(cnf):
            raise RuntimeError(f"CNF hash mismatch for {mask}")
        log = prefix.with_suffix(".drat-trim.log")
        if "s VERIFIED" not in log.read_text(errors="replace"):
            raise RuntimeError(f"stored proof verification missing for {mask}")
        if args.verify_proofs:
            if args.drat_trim is None:
                parser.error("--drat-trim is required with --verify-proofs")
            with tempfile.TemporaryDirectory(prefix=f"f27-gram-{mask}-") as directory:
                raw_cnf = Path(directory) / "formula.cnf"
                raw_proof = Path(directory) / "proof.drat"
                materialize(cnf, raw_cnf)
                materialize(proof, raw_proof)
                completed = subprocess.run(
                    [str(args.drat_trim), str(raw_cnf), str(raw_proof)],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    check=False,
                )
            if completed.returncode != 0 or "s VERIFIED" not in completed.stdout:
                raise RuntimeError(f"fresh DRAT replay failed for {mask}")
        print(f"PASS_BINARY_GRAM_UNSAT mask={mask} cnf_sha256={uncompressed_sha256(cnf)}")

    for kind, masks in FEASIBLE.items():
        for mask in masks:
            label = f"{kind.replace('+', 'p')}_{mask}"
            path = args.bundle / f"sat_{label}.candidate.json"
            replay_candidate(path)
            print(f"PASS_BINARY_GRAM_WITNESS kind={kind} mask={mask} sha256={sha256(path)}")

    print("PASS_F27_U_REDUCTION_EXHAUSTIVE viable_orbits=6")


if __name__ == "__main__":
    main()
