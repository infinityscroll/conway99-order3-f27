#!/usr/bin/env python3
"""Bit-blasted certificate CNF for the f=27 aggregate type-edge obstruction.

This emits the exact integer system used by ``f27_type_edge_milp.py`` without
trusting an integer-programming solver.  Every bounded integer is represented
in ordinary little-endian binary, and every linear equality is implemented by
Tseitin-certified ripple adders.  External SAT UNSAT plus a checked DRAT proof
therefore certifies infeasibility of the necessary aggregate system.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path

from pysat.formula import CNF, IDPool

from f27_binary_gram_cnf import allowed_cross_row_types, u_and_gram
from z3_quotient_manifold_cnf import parse_partition


def row_bits(mask: int) -> tuple[int, ...]:
    return tuple((mask >> j) & 1 for j in range(6))


def normalized_cnf(cnf: CNF) -> CNF:
    clauses: list[list[int]] = []
    for clause in cnf.clauses:
        seen: set[int] = set()
        cleaned: list[int] = []
        tautology = False
        for literal in clause:
            if -literal in seen:
                tautology = True
                break
            if literal not in seen:
                seen.add(literal)
                cleaned.append(literal)
        if not tautology:
            clauses.append(cleaned)
    return CNF(from_clauses=clauses)


class Circuit:
    def __init__(self) -> None:
        self.cnf = CNF()
        self.vpool = IDPool()
        self.true = self.vpool.id(("constant", True))
        self.cnf.append([self.true])

    @property
    def false(self) -> int:
        return -self.true

    def xor2(self, a: int, b: int, name: object) -> int:
        out = self.vpool.id(("xor", name))
        self.cnf.extend([
            [a, b, -out],
            [-a, -b, -out],
            [a, -b, out],
            [-a, b, out],
        ])
        return out

    def majority(self, a: int, b: int, c: int, name: object) -> int:
        out = self.vpool.id(("majority", name))
        self.cnf.extend([
            [-a, -b, out],
            [-a, -c, out],
            [-b, -c, out],
            [a, b, -out],
            [a, c, -out],
            [b, c, -out],
        ])
        return out

    def add(self, left: list[int], right: list[int], name: object) -> list[int]:
        width = max(len(left), len(right))
        carry = self.false
        result: list[int] = []
        for bit in range(width):
            a = left[bit] if bit < len(left) else self.false
            b = right[bit] if bit < len(right) else self.false
            pair = self.xor2(a, b, (name, bit, "pair"))
            result.append(self.xor2(pair, carry, (name, bit, "sum")))
            carry = self.majority(a, b, carry, (name, bit, "carry"))
        result.append(carry)
        return result

    def sum_vectors(self, vectors: list[list[int]], name: object) -> list[int]:
        if not vectors:
            return [self.false]
        layer = vectors
        depth = 0
        while len(layer) > 1:
            following: list[list[int]] = []
            for index in range(0, len(layer), 2):
                if index + 1 == len(layer):
                    following.append(layer[index])
                else:
                    following.append(self.add(layer[index], layer[index + 1],
                                              (name, depth, index // 2)))
            layer = following
            depth += 1
        return layer[0]

    def weighted_sum(self, terms: list[tuple[int, list[int]]], name: object) -> list[int]:
        vectors: list[list[int]] = []
        for term_index, (coefficient, bits) in enumerate(terms):
            if coefficient < 0:
                raise ValueError("weighted_sum accepts only nonnegative coefficients")
            shift = 0
            remaining = coefficient
            while remaining:
                if remaining & 1:
                    vectors.append([self.false] * shift + bits)
                remaining >>= 1
                shift += 1
        return self.sum_vectors(vectors, name)

    def constant_bits(self, value: int) -> list[int]:
        if value < 0:
            raise ValueError("negative constant")
        width = max(1, value.bit_length())
        return [self.true if (value >> bit) & 1 else self.false for bit in range(width)]

    def equal_vectors(self, left: list[int], right: list[int]) -> None:
        width = max(len(left), len(right))
        for bit in range(width):
            a = left[bit] if bit < len(left) else self.false
            b = right[bit] if bit < len(right) else self.false
            self.cnf.append([-a, b])
            self.cnf.append([a, -b])

    def bounded_integer(self, name: object, width: int, upper: int) -> list[int]:
        bits = [self.vpool.id(("integer", name, bit)) for bit in range(width)]
        for forbidden in range(upper + 1, 1 << width):
            self.cnf.append([
                -bits[bit] if (forbidden >> bit) & 1 else bits[bit]
                for bit in range(width)
            ])
        return bits


def build(partition: tuple[int, ...], u_mask: str) -> tuple[CNF, IDPool, dict[str, object]]:
    u, gram = u_and_gram(partition, u_mask)
    types = allowed_cross_row_types(u)
    row = {r: row_bits(r) for r in types}
    degree = {r: 12 - sum(row[r]) for r in types}
    demand = {
        r: tuple(6 - 3 * row[r][j] - sum(row[r][k] * u[k][j] for k in range(6))
                 for j in range(6))
        for r in types
    }
    pairs = [(r, s) for i, r in enumerate(types) for s in types[i:]
             if sum(a * b for a, b in zip(row[r], row[s])) <= 1]

    circuit = Circuit()
    n = {r: circuit.bounded_integer(("multiplicity", r), 5, 27) for r in types}
    # X has 27 vertices of maximum degree 12, hence at most 162 edges total.
    e = {pair: circuit.bounded_integer(("type_edges", pair), 8, 162) for pair in pairs}
    equation_count = 0

    def equation(coefficients: list[tuple[int, list[int]]], rhs: int, name: object) -> None:
        nonlocal equation_count
        positive = [(coefficient, bits) for coefficient, bits in coefficients if coefficient > 0]
        negative = [(-coefficient, bits) for coefficient, bits in coefficients if coefficient < 0]
        left = circuit.weighted_sum(positive, (name, "left"))
        right_terms = circuit.weighted_sum(negative, (name, "right_variables"))
        right = circuit.add(right_terms, circuit.constant_bits(rhs), (name, "right_constant"))
        circuit.equal_vectors(left, right)
        equation_count += 1

    equation([(1, n[r]) for r in types], 27, "vertex_count")
    for j in range(6):
        equation([(row[r][j], n[r]) for r in types], gram[j][j], ("gram_diag", j))
    for i in range(6):
        for j in range(i + 1, 6):
            equation([(row[r][i] * row[r][j], n[r]) for r in types], gram[i][j],
                     ("gram_offdiag", i, j))

    for r in types:
        coefficients: list[tuple[int, list[int]]] = [(-degree[r], n[r])]
        for pair in pairs:
            a, b = pair
            if a == b == r:
                coefficients.append((2, e[pair]))
            elif a == r or b == r:
                coefficients.append((1, e[pair]))
        equation(coefficients, 0, ("degree", r))

        for j in range(6):
            coefficients = [(-demand[r][j], n[r])]
            for pair in pairs:
                a, b = pair
                if a == b == r and row[r][j]:
                    coefficients.append((2, e[pair]))
                elif a == r and row[b][j]:
                    coefficients.append((1, e[pair]))
                elif b == r and row[a][j]:
                    coefficients.append((1, e[pair]))
            equation(coefficients, 0, ("column_incidence", r, j))

    result_cnf = normalized_cnf(circuit.cnf)
    metadata: dict[str, object] = {
        "partition": list(partition),
        "u_mask": u_mask,
        "U": u,
        "gram": gram,
        "allowed_row_types": types,
        "compatible_type_pairs": len(pairs),
        "input_integer_variables": len(n) + len(e),
        "linear_equations": equation_count,
        "variables": circuit.vpool.top,
        "clauses": len(result_cnf.clauses),
        "scope": "exact_bitblast_of_necessary_f27_type_edge_system",
    }
    return result_cnf, circuit.vpool, metadata


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--partition", required=True)
    parser.add_argument("--u-mask", required=True)
    parser.add_argument("--cnf", required=True, type=Path)
    parser.add_argument("--metadata", required=True, type=Path)
    parser.add_argument("--exclude-multiplicities", type=Path)
    args = parser.parse_args()
    partition = parse_partition(args.partition, 6)
    cnf, vpool, metadata = build(partition, args.u_mask)
    if args.exclude_multiplicities is not None:
        reference_raw = json.loads(args.exclude_multiplicities.read_text())
        reference = {int(mask): int(count) for mask, count in reference_raw.items()}
        allowed = [int(mask) for mask in metadata["allowed_row_types"]]
        if set(reference) - set(allowed):
            raise ValueError("reference contains a disallowed row type")
        if sum(reference.values()) != 27 or any(not 0 <= count <= 27 for count in reference.values()):
            raise ValueError("reference multiplicities must be nonnegative and total 27")
        exclusion = []
        for mask in allowed:
            count = reference.get(mask, 0)
            for bit in range(5):
                variable = vpool.id(("integer", ("multiplicity", mask), bit))
                exclusion.append(-variable if (count >> bit) & 1 else variable)
        cnf.append(exclusion)
        metadata["excluded_multiplicity_vector"] = {
            str(mask): reference.get(mask, 0) for mask in allowed
        }
        metadata["clauses"] = len(cnf.clauses)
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
    print("PASS_F27_TYPE_EDGE_CNF_GENERATION")


if __name__ == "__main__":
    main()
