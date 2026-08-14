#!/usr/bin/env python3
"""Certificate-grade binary Gram gate for an f=27 Conway Z3 U block.

For fixed U, the 27x6 cross block C is binary and must satisfy

    C^T C = 12 I + 6 J - U^2 - U.

The 27 rows are unordered.  We encode their multiplicities exactly: for each
of the 64 binary row types, y[mask,t] means its multiplicity is at least t,
where 1 <= t <= 27.  Prefix clauses make this a unique unary representation.
All remaining constraints are ordinary unweighted cardinality equalities.

SAT produces a directly replayable multiset.  UNSAT may be promoted only with
an independently checked DRAT proof for the emitted byte-identical CNF.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from z3_quotient_manifold_cnf import fixed_factor, nontriangle_optional_edges, parse_partition


F = 27
N = 33


def u_and_gram(partition: tuple[int, ...], u_mask: str) -> tuple[list[list[int]], list[list[int]]]:
    factor = fixed_factor(F, partition)
    optional = nontriangle_optional_edges(F, partition)
    if len(optional) != 9 or len(u_mask) != 9 or any(bit not in "01" for bit in u_mask):
        raise ValueError("f=27 U mask must contain exactly nine binary digits")
    u = [[0] * 6 for _ in range(6)]
    for i, j in factor:
        a, b = i - F, j - F
        u[a][b] = u[b][a] = 2
    for (i, j), bit in zip(optional, u_mask):
        if bit == "1":
            a, b = i - F, j - F
            u[a][b] = u[b][a] = 1
    gram = [[0] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            square = sum(u[i][k] * u[k][j] for k in range(6))
            gram[i][j] = 12 * int(i == j) + 6 - square - u[i][j]
    return u, gram


def allowed_cross_row_types(u: list[list[int]]) -> list[int]:
    """Necessary row types from the exact block equation XC=6J-3C-CU."""
    result = []
    for mask in range(64):
        row = [(mask >> j) & 1 for j in range(6)]
        internal_degree = 12 - sum(row)
        neighbor_counts = [
            6 - 3 * row[j] - sum(row[k] * u[k][j] for k in range(6))
            for j in range(6)
        ]
        if all(0 <= value <= internal_degree for value in neighbor_counts):
            result.append(mask)
    return result


def build(
    partition: tuple[int, ...],
    u_mask: str,
    cross_local_gate: bool = False,
) -> tuple[CNF, IDPool, dict[str, object]]:
    u, gram = u_and_gram(partition, u_mask)
    if any(value < 0 for row in gram for value in row):
        raise ValueError("negative Gram entry: the support is already impossible")
    vpool = IDPool()
    y = {(mask, threshold): vpool.id(("multiplicity_at_least", mask, threshold))
         for mask in range(64) for threshold in range(1, 28)}
    cnf = CNF()

    # Unique unary representation of each nonnegative multiplicity <= 27.
    for mask in range(64):
        for threshold in range(1, 27):
            cnf.append([-y[mask, threshold + 1], y[mask, threshold]])

    allowed_rows = allowed_cross_row_types(u)
    if cross_local_gate:
        for mask in range(64):
            if mask not in allowed_rows:
                cnf.append([-y[mask, 1]])

    def equals(literals: list[int], bound: int) -> None:
        encoded = CardEnc.equals(lits=literals, bound=bound, vpool=vpool, encoding=EncType.seqcounter)
        cnf.extend(encoded.clauses)

    equals(list(y.values()), 27)
    for column in range(6):
        literals = [y[mask, threshold]
                    for mask in range(64) if (mask >> column) & 1
                    for threshold in range(1, 28)]
        equals(literals, gram[column][column])
    for i in range(6):
        for j in range(i + 1, 6):
            literals = [y[mask, threshold]
                        for mask in range(64) if ((mask >> i) & 1) and ((mask >> j) & 1)
                        for threshold in range(1, 28)]
            equals(literals, gram[i][j])

    metadata: dict[str, object] = {
        "triangle_orbits": F,
        "partition": list(partition),
        "u_mask": u_mask,
        "U": u,
        "gram": gram,
        "cross_local_gate": cross_local_gate,
        "allowed_binary_row_types": allowed_rows,
        "multiplicity_variables": len(y),
        "variables": vpool.top,
        "clauses": len(cnf.clauses),
        "scope": "exact_existence_of_a_27x6_binary_matrix_with_prescribed_gram",
    }
    return cnf, vpool, metadata


def parse_positive_model(path: Path) -> set[int]:
    positive: set[int] = set()
    saw_sat = False
    for line in path.read_text(errors="replace").splitlines():
        if line.startswith("s "):
            if "UNSAT" in line:
                raise ValueError("cannot decode UNSAT output")
            saw_sat |= "SAT" in line
        if line.startswith("v "):
            positive.update(value for value in map(int, line[2:].split()) if value > 0)
    if not saw_sat:
        raise ValueError("solver output has no SAT status")
    return positive


def decode(
    partition: tuple[int, ...],
    u_mask: str,
    solver_output: Path,
    output: Path,
    cross_local_gate: bool = False,
) -> None:
    _, vpool, metadata = build(partition, u_mask, cross_local_gate)
    positive = parse_positive_model(solver_output)
    multiplicities = []
    for mask in range(64):
        count = sum(vpool.id(("multiplicity_at_least", mask, threshold)) in positive for threshold in range(1, 28))
        multiplicities.append(count)
    # Direct replay, independent of all sequential-counter auxiliaries.
    _, gram = u_and_gram(partition, u_mask)
    if sum(multiplicities) != 27:
        raise RuntimeError("decoded multiplicities do not total 27")
    replay = [[sum(count for mask, count in enumerate(multiplicities)
                   if ((mask >> i) & 1) and ((mask >> j) & 1))
               for j in range(6)] for i in range(6)]
    if replay != gram:
        raise RuntimeError("decoded multiplicities fail exact Gram replay")
    metadata["binary_row_multiplicities"] = multiplicities
    metadata["source_solver_output"] = str(solver_output.resolve())
    temporary = output.with_suffix(output.suffix + ".tmp")
    temporary.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, output)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--partition", required=True)
    parser.add_argument("--u-mask", required=True)
    parser.add_argument("--cross-local-gate", action="store_true")
    parser.add_argument("--cnf", type=Path)
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--decode-solver-output", type=Path)
    parser.add_argument("--candidate", type=Path)
    args = parser.parse_args()
    partition = parse_partition(args.partition, N - F)
    if args.decode_solver_output is not None:
        if args.candidate is None:
            parser.error("--candidate is required with --decode-solver-output")
        decode(partition, args.u_mask, args.decode_solver_output, args.candidate, args.cross_local_gate)
        print("PASS_DECODED_BINARY_GRAM_REALIZATION")
        return
    if args.cnf is None or args.metadata is None:
        parser.error("--cnf and --metadata are required for generation")
    cnf, _, metadata = build(partition, args.u_mask, args.cross_local_gate)
    args.cnf.parent.mkdir(parents=True, exist_ok=True)
    cnf.to_file(str(args.cnf))
    header = args.cnf.read_text().splitlines()[0]
    expected = f"p cnf {metadata['variables']} {metadata['clauses']}"
    if header != expected:
        raise RuntimeError(f"DIMACS header mismatch: {header!r} != {expected!r}")
    metadata["cnf_sha256"] = hashlib.sha256(args.cnf.read_bytes()).hexdigest()
    temporary = args.metadata.with_suffix(args.metadata.suffix + ".tmp")
    temporary.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, args.metadata)
    print(json.dumps(metadata, sort_keys=True))
    print("PASS_F27_BINARY_GRAM_CNF_GENERATION")


if __name__ == "__main__":
    main()
