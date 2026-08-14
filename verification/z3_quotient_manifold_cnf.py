#!/usr/bin/env python3
"""Exact CNF for a fixed 2-factor type of a Conway Z3 orbit matrix.

The matrix is B=2D+S+M on 33 vertices.  D marks the first f triangle
orbits, S is a simple 12-regular graph, and M is a fixed canonical
2-factor on the remaining vertices with M<=S.  The full off-diagonal
identity B^2+B=12I+6J is encoded exactly.  Diagonal identities follow
from the manifold degree conditions and are rechecked on decoded models.

SAT yields only an orbit matrix; it is not a Conway graph until a full
99-vertex lift is constructed and independently verified.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


N = 33


def partitions_at_least_three(total: int, minimum: int = 3) -> list[tuple[int, ...]]:
    answer: list[tuple[int, ...]] = []

    def visit(left: int, floor: int, parts: list[int]) -> None:
        if left == 0:
            answer.append(tuple(parts))
            return
        for value in range(floor, left + 1):
            if left - value == 1 or left - value == 2:
                continue
            parts.append(value)
            visit(left - value, value, parts)
            parts.pop()

    visit(total, minimum, [])
    return answer


def parse_partition(text: str, total: int) -> tuple[int, ...]:
    result = tuple(sorted(int(x) for x in text.replace("+", ",").split(",") if x))
    if sum(result) != total or any(x < 3 for x in result):
        raise ValueError(f"partition {result} is not a cycle partition of {total}")
    return result


def fixed_factor(f: int, partition: tuple[int, ...]) -> set[tuple[int, int]]:
    current = f
    edges: set[tuple[int, int]] = set()
    for size in partition:
        vertices = list(range(current, current + size))
        for a, b in zip(vertices, vertices[1:] + vertices[:1]):
            edges.add((min(a, b), max(a, b)))
        current += size
    if current != N:
        raise ValueError("cycle partition does not consume all nontriangle vertices")
    return edges


def guarded(cnf: CNF, clauses: list[list[int]], guard: int | None) -> None:
    for clause in clauses:
        cnf.append(([guard] if guard is not None else []) + clause)


def conditional_equals(
    cnf: CNF,
    vpool: IDPool,
    literals: list[int],
    bound: int,
    guard: int | None,
) -> None:
    """Enforce sum(literals)=bound when guard is false/unset."""
    if bound < 0 or bound > len(literals):
        guarded(cnf, [[]], guard)
        return
    encoded = CardEnc.equals(lits=literals, bound=bound, vpool=vpool, encoding=EncType.seqcounter)
    guarded(cnf, encoded.clauses, guard)


def append_lex_leq(
    cnf: CNF,
    vpool: IDPool,
    left: list[int],
    right: list[int],
    tag: tuple[object, ...],
) -> None:
    """Append the exact Boolean lexicographic constraint left <= right."""
    if len(left) != len(right):
        raise ValueError("lex vectors have different lengths")
    prefix = vpool.id(("lex-prefix", *tag, 0))
    cnf.append([prefix])
    for index, (x, y) in enumerate(zip(left, right)):
        # If the preceding coordinates agree, the first difference cannot be 1>0.
        cnf.append([-prefix, -x, y])
        if index + 1 == len(left):
            continue
        following = vpool.id(("lex-prefix", *tag, index + 1))
        # following <-> prefix AND (x <-> y)
        cnf.append([-following, prefix])
        cnf.append([-following, -x, y])
        cnf.append([-following, x, -y])
        cnf.append([-prefix, -x, -y, following])
        cnf.append([-prefix, x, y, following])
        prefix = following


def canonical_cycle_blocks(
    f: int,
    partition: tuple[int, ...],
    order: int = N,
) -> list[tuple[int, ...]]:
    """Return the canonical vertex blocks of the fixed nontriangle cycles."""
    current = f
    blocks: list[tuple[int, ...]] = []
    for size in partition:
        blocks.append(tuple(range(current, current + size)))
        current += size
    if current != order:
        raise ValueError("cycle partition does not consume all nontriangle vertices")
    return blocks


def factor_edges_from_blocks(blocks: list[tuple[int, ...]]) -> set[tuple[int, int]]:
    """Return the undirected edge set of a list of canonical cycle blocks."""
    edges: set[tuple[int, int]] = set()
    for block in blocks:
        for a, b in zip(block, block[1:] + block[:1]):
            edges.add((min(a, b), max(a, b)))
    return edges


def factor_symmetry_generators(
    f: int,
    partition: tuple[int, ...],
    order: int = N,
) -> list[tuple[str, tuple[int, ...]]]:
    """Generators of S_f x Aut(M), as permutations of all vertices.

    Each fixed cycle gets rotation and reflection generators.  Adjacent swaps
    of equal-length cycle blocks generate the component-permutation factors of
    Aut(M).  Adjacent transpositions generate S_f.  Every returned permutation
    is checked to preserve both the triangle block and the fixed factor M.
    """
    blocks = canonical_cycle_blocks(f, partition, order)
    factor = factor_edges_from_blocks(blocks)
    identity = tuple(range(order))
    answer: list[tuple[str, tuple[int, ...]]] = []
    seen: set[tuple[int, ...]] = set()

    def add(name: str, changes: dict[int, int]) -> None:
        permutation = list(identity)
        for source, target in changes.items():
            permutation[source] = target
        frozen = tuple(permutation)
        if sorted(frozen) != list(range(order)):
            raise AssertionError(f"non-bijective symmetry generator {name}")
        if {frozen[i] for i in range(f)} != set(range(f)):
            raise AssertionError(f"symmetry generator {name} does not preserve triangle vertices")
        image = {
            (min(frozen[i], frozen[j]), max(frozen[i], frozen[j]))
            for i, j in factor
        }
        if image != factor:
            raise AssertionError(f"symmetry generator {name} does not preserve the fixed factor")
        if frozen != identity and frozen not in seen:
            seen.add(frozen)
            answer.append((name, frozen))

    for i in range(f - 1):
        add(f"triangle-swap-{i}-{i + 1}", {i: i + 1, i + 1: i})

    for block_index, block in enumerate(blocks):
        size = len(block)
        add(
            f"cycle-{block_index}-rotate",
            {block[position]: block[(position + 1) % size] for position in range(size)},
        )
        add(
            f"cycle-{block_index}-reflect",
            {block[position]: block[(-position) % size] for position in range(size)},
        )

    blocks_by_size: dict[int, list[int]] = {}
    for block_index, block in enumerate(blocks):
        blocks_by_size.setdefault(len(block), []).append(block_index)
    for size, indices in sorted(blocks_by_size.items()):
        for left_index, right_index in zip(indices, indices[1:]):
            left, right = blocks[left_index], blocks[right_index]
            changes = {left[position]: right[position] for position in range(size)}
            changes.update({right[position]: left[position] for position in range(size)})
            add(f"cycle-{size}-swap-{left_index}-{right_index}", changes)

    return answer


def append_global_generator_lex_leaders(
    cnf: CNF,
    vpool: IDPool,
    edge_var: dict[tuple[int, int], int],
    generators: list[tuple[str, tuple[int, ...]]],
) -> dict[str, int]:
    """Require the complete support vector to be <= each generator image.

    A globally least member of every S_f x Aut(M) orbit satisfies all these
    inequalities, so adding them cannot remove an entire orbit.  The vector is
    the lexicographic list of every undirected support edge.  Factor-edge
    coordinates are retained; their fixed equal values do not affect the order.
    Generator inequalities need not select a unique representative; this is
    safe symmetry breaking, not a claim of complete canonicalization.
    """
    edges = list(edge_var)
    encoded_coordinates: dict[str, int] = {}
    for name, permutation in generators:
        pairs: list[tuple[tuple[int, int], tuple[int, int]]] = []
        for edge in edges:
            i, j = edge
            image = min(permutation[i], permutation[j]), max(permutation[i], permutation[j])
            pairs.append((edge, image))
        # Coordinates fixed by this permutation compare a variable with itself.
        # Deleting those equal positions is exactly equivalent to retaining them
        # in the full-vector lex comparison and greatly reduces the CNF.
        moved = [(edge, image) for edge, image in pairs if edge != image]
        if not moved:
            raise AssertionError(f"symmetry generator {name} fixes every support edge")
        append_lex_leq(
            cnf,
            vpool,
            [edge_var[edge] for edge, _ in moved],
            [edge_var[image] for _, image in moved],
            ("global-generator", name),
        )
        encoded_coordinates[name] = len(moved)
    return encoded_coordinates


def nontriangle_optional_edges(f: int, partition: tuple[int, ...]) -> list[tuple[int, int]]:
    """Return non-factor edges internal to the nontriangle block, canonically."""
    factor = fixed_factor(f, partition)
    return [
        (i, j)
        for i in range(f, N)
        for j in range(i + 1, N)
        if (i, j) not in factor
    ]


def validate_u_mask(f: int, partition: tuple[int, ...], u_mask: str | None) -> str | None:
    if u_mask is None:
        return None
    if f != 27 or partition not in ((6,), (3, 3)):
        raise ValueError("--u-mask is currently defined only for the exhaustive f=27 partitions 6 and 3+3")
    optional = nontriangle_optional_edges(f, partition)
    if len(u_mask) != len(optional) or any(bit not in "01" for bit in u_mask):
        raise ValueError(f"u-mask must contain exactly {len(optional)} binary digits")
    return u_mask


def build(
    f: int,
    partition: tuple[int, ...],
    triangle_degree0: int | None,
    u_mask: str | None = None,
    triangle_row0_is_max: bool = False,
    triangle_row0_cross_mask: str | None = None,
    sort_triangle_cross_rows: bool = False,
    global_lex_generators: bool = False,
) -> tuple[CNF, IDPool, dict[tuple[int, int], int], dict[str, object]]:
    u_mask = validate_u_mask(f, partition, u_mask)
    if global_lex_generators and (
        triangle_degree0 is not None
        or triangle_row0_is_max
        or triangle_row0_cross_mask is not None
        or sort_triangle_cross_rows
    ):
        raise ValueError(
            "global-lex-generators cannot be combined with triangle-row0 or "
            "sort-triangle-cross-rows shards; those constraints are not invariant "
            "under the full S_f action"
        )
    if global_lex_generators and u_mask is not None:
        raise ValueError(
            "global-lex-generators cannot be combined with a fixed u-mask; an "
            "arbitrary mask is not invariant under Aut(M)"
        )
    if sort_triangle_cross_rows and (
        triangle_degree0 is not None
        or triangle_row0_is_max
        or triangle_row0_cross_mask is not None
    ):
        raise ValueError(
            "sort-triangle-cross-rows cannot be combined with triangle-row0 shards; "
            "both consume the same S_f relabeling"
        )
    if triangle_row0_is_max and triangle_degree0 is None:
        raise ValueError("triangle-row0-is-max requires triangle-row0-degree")
    if triangle_row0_cross_mask is not None:
        if triangle_degree0 is None:
            raise ValueError("triangle-row0-cross-mask requires triangle-row0-degree")
        if len(triangle_row0_cross_mask) != N - f or any(bit not in "01" for bit in triangle_row0_cross_mask):
            raise ValueError(f"triangle row-0 cross mask must contain exactly {N-f} binary digits")
        if triangle_row0_cross_mask.count("1") != 12 - triangle_degree0:
            raise ValueError("triangle row-0 cross mask weight must equal 12 minus its triangle degree")
    vpool = IDPool()
    edge_var = {(i, j): vpool.id(("s", i, j)) for i in range(N) for j in range(i + 1, N)}
    factor = fixed_factor(f, partition)
    cnf = CNF()

    def s(i: int, j: int) -> int:
        if i == j:
            raise ValueError("no support loop variable")
        return edge_var[(min(i, j), max(i, j))]

    def m(i: int, j: int) -> int:
        return int(i != j and (min(i, j), max(i, j)) in factor)

    # S is 12-regular and contains the fixed M.
    for i in range(N):
        row = [s(i, j) for j in range(N) if i != j]
        cnf.extend(CardEnc.equals(row, bound=12, vpool=vpool, encoding=EncType.seqcounter).clauses)
    for edge in factor:
        cnf.append([edge_var[edge]])

    global_generators: list[tuple[str, tuple[int, ...]]] = []
    global_lex_coordinate_counts: dict[str, int] = {}
    if global_lex_generators:
        global_generators = factor_symmetry_generators(f, partition)
        global_lex_coordinate_counts = append_global_generator_lex_leaders(
            cnf, vpool, edge_var, global_generators
        )

    # The f triangle orbits are freely relabelable while the canonical
    # nontriangle 2-factor remains fixed.  Therefore some representative of
    # every orbit-matrix is obtained by sorting the f binary cross rows.  This
    # is optional so pre-existing formulas remain byte-identical.
    if sort_triangle_cross_rows:
        for i in range(f - 1):
            append_lex_leq(
                cnf,
                vpool,
                [s(i, j) for j in range(f, N)],
                [s(i + 1, j) for j in range(f, N)],
                ("triangle-cross-row", i),
            )

    # Exhaustive f=27 shard: the six-vertex nontriangle support is fixed up to
    # the stabilizer of the canonical 2-factor.  The bit order is the
    # lexicographic list of non-factor pairs returned above.  These are plain
    # support units; the factor edges already carry the second unit of B.
    optional_u_edges = nontriangle_optional_edges(f, partition)
    if u_mask is not None:
        for edge, bit in zip(optional_u_edges, u_mask):
            cnf.append([edge_var[edge] if bit == "1" else -edge_var[edge]])

    # Optional WLOG shard: under S_f, row 0 has a prefix of a neighbors among
    # the other triangle vertices.  We do not canonicalize its M-vertices.
    if triangle_degree0 is not None:
        a = triangle_degree0
        if not (0 <= a <= f - 1 and 12 - a <= N - f):
            cnf.append([])
        else:
            for j in range(1, f):
                cnf.append([s(0, j) if j <= a else -s(0, j)])
            if triangle_row0_is_max:
                for i in range(1, f):
                    row_inside = [s(i, j) for j in range(f) if j != i]
                    cnf.extend(CardEnc.atmost(
                        row_inside,
                        bound=a,
                        vpool=vpool,
                        encoding=EncType.seqcounter,
                    ).clauses)
            if triangle_row0_cross_mask is not None:
                for j, bit in zip(range(f, N), triangle_row0_cross_mask):
                    cnf.append([s(0, j) if bit == "1" else -s(0, j)])

    product_variables = 0
    pair_constraints = 0
    for i in range(N):
        di = int(i < f)
        for j in range(i + 1, N):
            dj = int(j < f)
            literals: list[int] = []
            constant = 0
            for k in range(N):
                if k == i or k == j:
                    continue
                sik, sjk = s(i, k), s(j, k)
                z = vpool.id(("and", i, j, k))
                cnf.append([-z, sik])
                cnf.append([-z, sjk])
                cnf.append([z, -sik, -sjk])
                literals.append(z)
                product_variables += 1
                if m(j, k):
                    literals.append(sik)
                if m(i, k):
                    literals.append(sjk)
                if m(i, k) and m(j, k):
                    constant += 1

            sij = s(i, j)
            if m(i, j):
                # Both endpoints are nontriangle, B_ij=2, target other sum 4.
                conditional_equals(cnf, vpool, literals, 4 - constant, None)
            else:
                # If S_ij=0, target is 6.  A positive literal guard means the
                # clauses are active exactly when S_ij is false.
                conditional_equals(cnf, vpool, literals, 6 - constant, sij)
                coefficient = 1 + 2 * di + 2 * dj
                # If S_ij=1, target is 6-coefficient.  Guard -S_ij activates
                # the clauses exactly when the edge is present.
                conditional_equals(cnf, vpool, literals, 6 - coefficient - constant, -sij)
            pair_constraints += 1

    metadata: dict[str, object] = {
        "order": N,
        "triangle_orbits": f,
        "nontriangle_cycle_partition": list(partition),
        "triangle_row0_triangle_degree": triangle_degree0,
        "triangle_row0_is_max": triangle_row0_is_max,
        "triangle_row0_cross_mask": triangle_row0_cross_mask,
        "sort_triangle_cross_rows": sort_triangle_cross_rows,
        "nontriangle_optional_edges": [list(edge) for edge in optional_u_edges],
        "nontriangle_support_mask": u_mask,
        "support_variables": len(edge_var),
        "product_variables": product_variables,
        "pair_constraints": pair_constraints,
        "variables": vpool.top,
        "clauses": len(cnf.clauses),
        "scope": "exact_z3_orbit_matrix_only_not_99_vertex_graph",
    }
    if global_lex_generators:
        metadata.update({
            "global_lex_generators": True,
            "global_lex_generator_count": len(global_generators),
            "global_lex_generator_names": [name for name, _ in global_generators],
            "global_lex_encoded_coordinates": global_lex_coordinate_counts,
            "global_lex_vector": "all_support_edges_in_lexicographic_pair_order",
        })
    return cnf, vpool, edge_var, metadata


def decode(model_path: Path, metadata_path: Path, output: Path) -> None:
    metadata = json.loads(metadata_path.read_text())
    f = int(metadata["triangle_orbits"])
    partition = tuple(metadata["nontriangle_cycle_partition"])
    _, _, edge_var, _ = build(
        f,
        partition,
        metadata["triangle_row0_triangle_degree"],
        metadata.get("nontriangle_support_mask"),
        bool(metadata.get("triangle_row0_is_max", False)),
        metadata.get("triangle_row0_cross_mask"),
        bool(metadata.get("sort_triangle_cross_rows", False)),
        bool(metadata.get("global_lex_generators", False)),
    )
    positive: set[int] = set()
    saw_status = False
    for line in model_path.read_text(errors="replace").splitlines():
        if line.startswith("s "):
            if "UNSAT" in line:
                raise ValueError("cannot decode an UNSAT solver output")
            if "SAT" in line:
                saw_status = True
        if line.startswith("v "):
            positive.update(x for x in map(int, line[2:].split()) if x > 0)
    if not saw_status:
        raise ValueError("solver output has no SAT status")
    factor = fixed_factor(f, partition)
    matrix = [[0] * N for _ in range(N)]
    for i in range(f):
        matrix[i][i] = 2
    for edge, variable in edge_var.items():
        if variable in positive:
            i, j = edge
            matrix[i][j] = matrix[j][i] = 1
    for i, j in factor:
        matrix[i][j] += 1
        matrix[j][i] += 1
    payload = {
        "metadata": metadata,
        "matrix": matrix,
        "source_solver_output": str(model_path.resolve()),
    }
    temporary = output.with_suffix(output.suffix + ".tmp")
    temporary.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, output)


def main() -> None:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    listing = sub.add_parser("list")
    listing.add_argument("--triangle-orbits", type=int, choices=(6, 13, 20, 27), required=True)
    generate = sub.add_parser("generate")
    generate.add_argument("--triangle-orbits", type=int, choices=(6, 13, 20, 27), required=True)
    generate.add_argument("--partition", required=True)
    generate.add_argument("--triangle-row0-degree", type=int)
    generate.add_argument("--triangle-row0-is-max", action="store_true")
    generate.add_argument("--triangle-row0-cross-mask")
    generate.add_argument("--sort-triangle-cross-rows", action="store_true")
    generate.add_argument("--global-lex-generators", action="store_true")
    generate.add_argument("--u-mask")
    generate.add_argument("--cnf", type=Path, required=True)
    generate.add_argument("--metadata", type=Path, required=True)
    decoding = sub.add_parser("decode")
    decoding.add_argument("--solver-output", type=Path, required=True)
    decoding.add_argument("--metadata", type=Path, required=True)
    decoding.add_argument("--candidate", type=Path, required=True)
    args = parser.parse_args()

    if args.command == "list":
        for partition in partitions_at_least_three(N - args.triangle_orbits):
            print("+".join(map(str, partition)))
        return
    if args.command == "decode":
        decode(args.solver_output, args.metadata, args.candidate)
        print("DECODED_RAW_SAT_ORBIT_MATRIX")
        return

    partition = parse_partition(args.partition, N - args.triangle_orbits)
    cnf, _, _, metadata = build(
        args.triangle_orbits,
        partition,
        args.triangle_row0_degree,
        args.u_mask,
        args.triangle_row0_is_max,
        args.triangle_row0_cross_mask,
        args.sort_triangle_cross_rows,
        args.global_lex_generators,
    )
    args.cnf.parent.mkdir(parents=True, exist_ok=True)
    cnf.to_file(str(args.cnf))
    raw = args.cnf.read_text()
    header = raw.splitlines()[0]
    expected = f"p cnf {metadata['variables']} {metadata['clauses']}"
    if header != expected:
        raise RuntimeError(f"DIMACS header mismatch: {header!r} != {expected!r}")
    temporary = args.metadata.with_suffix(args.metadata.suffix + ".tmp")
    temporary.write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, args.metadata)
    print(json.dumps(metadata, sort_keys=True))
    print("PASS_EXACT_Z3_MANIFOLD_CNF_GENERATION")


if __name__ == "__main__":
    main()
