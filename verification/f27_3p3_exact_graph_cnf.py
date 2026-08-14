#!/usr/bin/env python3
"""Exact last-support quotient graph CNF for Conway-99's f=27 Z3 ansatz.

The aggregate certificate fixes the multiset of the 27 binary rows of C for
the sole surviving U support (3+3).  Rows are canonically grouped by type.  We
encode the simple graph X and impose the exact block equations

    X C = 6J - 3C - CU,
    X^2 + 5X + CC^T = 6I + 6J.

The second equation says an X-edge has 1-r.s common neighbours and a nonedge
has 6-r.s common neighbours.  SAT yields an exact quotient matrix; UNSAT plus
a checked DRAT proof eliminates the last f=27 support.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool

from f27_binary_gram_cnf import u_and_gram


PARTITION = (3, 3)
U_MASK = "001010100"
MULTIPLICITIES = {9: 2, 10: 2, 12: 5, 17: 2, 18: 5, 20: 2, 33: 5, 34: 2, 36: 2}


def row(mask: int) -> tuple[int, ...]:
    return tuple((mask >> j) & 1 for j in range(6))


def build() -> tuple[CNF, IDPool, dict[str, object]]:
    u, gram = u_and_gram(PARTITION, U_MASK)
    types = [mask for mask, count in MULTIPLICITIES.items() for _ in range(count)]
    if len(types) != 27:
        raise RuntimeError("bad fixed row multiset")
    rows = [row(mask) for mask in types]
    vpool = IDPool()
    edge = {(i, j): vpool.id(("edge", i, j)) for i in range(27) for j in range(i + 1, 27)}
    cnf = CNF()

    def x(i: int, j: int) -> int | None:
        if i == j:
            return None
        return edge[min(i, j), max(i, j)]

    def equals(literals: list[int], bound: int) -> None:
        if not 0 <= bound <= len(literals):
            cnf.append([])
            return
        encoded = CardEnc.equals(lits=literals, bound=bound, vpool=vpool,
                                 encoding=EncType.seqcounter)
        cnf.extend(encoded.clauses)

    # Degree and exact neighbours incident with each cross column.
    for i in range(27):
        equals([x(i, k) for k in range(27) if k != i], 12 - sum(rows[i]))
        for column in range(6):
            literals = [x(i, k) for k in range(27) if k != i and rows[k][column]]
            demand = 6 - 3 * rows[i][column] - sum(rows[i][q] * u[q][column]
                                                    for q in range(6))
            equals(literals, demand)

    common_variables = 0
    for i in range(27):
        for j in range(i + 1, 27):
            dot = sum(a * b for a, b in zip(rows[i], rows[j]))
            if dot >= 2:
                cnf.append([-x(i, j)])
            common = []
            for k in range(27):
                if k in (i, j):
                    continue
                auxiliary = vpool.id(("common_neighbor", i, j, k))
                a, b = x(i, k), x(j, k)
                cnf.extend([[-auxiliary, a], [-auxiliary, b], [auxiliary, -a, -b]])
                common.append(auxiliary)
                common_variables += 1

            # Conditional equality: edge -> common=1-dot; nonedge -> common=6-dot.
            # Gate each cardinality encoding by the opposite edge literal.
            for is_edge, bound in ((True, 1 - dot), (False, 6 - dot)):
                if not 0 <= bound <= len(common):
                    cnf.append([-x(i, j)] if is_edge else [x(i, j)])
                    continue
                encoded = CardEnc.equals(lits=common, bound=bound, vpool=vpool,
                                         encoding=EncType.seqcounter)
                gate = -x(i, j) if is_edge else x(i, j)
                cnf.extend([[gate] + clause for clause in encoded.clauses])

    metadata: dict[str, object] = {
        "partition": list(PARTITION),
        "u_mask": U_MASK,
        "U": u,
        "gram": gram,
        "ordered_cross_row_types": types,
        "multiplicities": {str(mask): count for mask, count in MULTIPLICITIES.items()},
        "edge_variables": len(edge),
        "common_neighbor_variables": common_variables,
        "variables": vpool.top,
        "clauses": len(cnf.clauses),
        "scope": "exact_f27_3p3_quotient_graph_with_fixed_cross_row_multiset",
    }
    return cnf, vpool, metadata


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--cnf", required=True, type=Path)
    parser.add_argument("--metadata", required=True, type=Path)
    args = parser.parse_args()
    cnf, _, metadata = build()
    args.cnf.parent.mkdir(parents=True, exist_ok=True)
    cnf.to_file(str(args.cnf))
    expected = f"p cnf {metadata['variables']} {metadata['clauses']}"
    if args.cnf.read_text().splitlines()[0] != expected:
        raise RuntimeError("DIMACS header mismatch")
    metadata["cnf_sha256"] = hashlib.sha256(args.cnf.read_bytes()).hexdigest()
    temporary = args.metadata.with_suffix(args.metadata.suffix + ".tmp")
    temporary.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, args.metadata)
    print(json.dumps(metadata, sort_keys=True))
    print("PASS_F27_3P3_EXACT_GRAPH_CNF_GENERATION")


if __name__ == "__main__":
    main()
