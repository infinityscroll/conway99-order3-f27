# No Conway-99 order-three quotient with 27 triangle orbits

## Statement

Let `B` be the symmetric 33 by 33 orbit matrix of a fixed-point-free
automorphism of order three of a putative `srg(99,14,1,2)`.  If exactly 27 of
the 33 vertex-orbits induce triangles (equivalently, `B_ii=2` on exactly 27
indices), then no such orbit matrix exists.

This is a certificate-backed closure of the `f=27` order-three subcase.  It
does **not** settle the Conway 99-graph problem: the trace-compatible cases
`f=6,13,20` remain open, as does the possibility of a graph with no order-three
automorphism.

This is an unrefereed research result. Substantial parts of the proof search,
formalization, certificate generation, and exposition were developed with
OpenAI Codex. Public availability does not establish novelty or priority.

## Exact reduction

Every such orbit matrix satisfies

```
B 1 = 14 1,
B^2 + B = 12 I + 6 J.
```

The diagonal equations imply `B=2D+S+M`, where `D` marks the 27 triangle
orbits, `S` is a simple 12-regular graph, and `M<=S` is a 2-factor on the six
nontriangle indices.  Hence `M` has type `C6` or `C3+C3`.  In block form,

```
B = [ 2I+X   C ]
    [  C^T   U ],
```

where `C` is binary.  The block equations are

```
C^T C = 12I + 6J - U^2 - U,
XC    = 6J - 3C - CU,
X^2 + 5X + CC^T = 6I + 6J.
```

An independent exhaustive stabilizer enumeration gives 11 positive
semidefinite support orbits for `C6` and one for `C3+C3`.  Six `C6` supports
already have no binary matrix `C` with the required Gram matrix; their six
CaDiCaL proofs replay under `drat-trim`.  The remaining supports are the five
`C6` masks

```
000000000  000000001  000001001  000001100  001100010
```

and the `C3+C3` mask `001010100`.

For a row type `r in {0,1}^6`, the cross equation fixes

```
deg_X(r) = 12-|r|,
N_j(r)   = 6 - 3r_j - (rU)_j.
```

If an `X`-edge joins types `r,s`, the top-left equation gives exactly
`1-r.s` common `X`-neighbors, so necessarily `r.s<=1`.  Aggregate integral
variables for row multiplicities and type-pair edge counts, with the exact
directed incidence equations above, form a necessary relaxation.  A fully
bit-blasted CNF of that integer system is UNSAT for all five remaining `C6`
supports.  Each external CaDiCaL DRAT proof was independently accepted by
`drat-trim`.

The same arithmetic CNF is SAT for the `C3+C3` support.  A second checked DRAT
proof shows that its row multiset is uniquely

```
type:          9  10  12  17  18  20  33  34  36
multiplicity:  2   2   5   2   5   2   5   2   2
```

after all other allowed types receive multiplicity zero.  Permuting the 27
triangle indices groups equal types without loss.  With this fixed `C`, an
exact graph CNF imposes every degree, every `XC` incidence, and for every pair
of vertices the conditional common-neighbor equality

```
edge:     common_X = 1-r.s,
nonedge:  common_X = 6-r.s.
```

That final formula has 101,370 variables and 218,589 clauses, SHA-256
`eb2699ac12f487b1f13b588d538b15d67aa7fae104b97c641064bf29f653bf28`.
CaDiCaL returned UNSAT; the 7,994,790-byte binary proof has SHA-256
`9ace58501bb69ce4f3e85e45aaabb275b478f8e13b55019e496906dabbc1d30a`,
and independent `drat-trim` returned `s VERIFIED`.

## Reproducible artifacts

- `verification/audit_f27_u_orbit_reduction.py`: exact 12-orbit support enumeration,
  initial six Gram obstructions, and six surviving Gram witnesses.
- `verification/f27_type_edge_cnf.py`: exact binary-adder CNF for the aggregate integer
  equations and the unique-multiplicity exclusion certificate.
- `verification/f27_3p3_exact_graph_cnf.py`: exact final graph CNF for the unique multiset.
- `verification/verify_f27_certificate_bundle.py`: fail-closed bundle verifier. It
  re-enumerates the 12 support orbits, checks the file manifest, regenerates
  all seven downstream CNFs byte-identically, replays the complete `C3+C3`
  SAT-control assignment against every clause and integer equation, and can
  independently replay all 13 DRAT proofs sequentially with `--fresh-proofs`.
- `artifacts/f27_type_edge_certificates/`: compressed byte-identical CNFs and DRATs,
  metadata with uncompressed hashes, verification logs, SAT control output,
  and `SHA256SUMS.txt`.
- `artifacts/f27_binary_gram_certificates/canonical/`: the six initial binary-Gram
  exclusions and the six surviving exact witnesses.

A fresh full run of the original bundle verifier on 2026-08-13 ended with
`PASS_F27_CERTIFICATE_BUNDLE fresh_proofs=True proofs=13`; the replay log is
`artifacts/f27_type_edge_certificates/FRESH_FULL_BUNDLE_REPLAY_20260813.log` (SHA-256
`31b14c04c571ed52beb01cae570d185173b9bdce5f15e1294fe26dad846fdf27`).

The arithmetic encoder was independently truth-table-audited at its XOR,
majority, ripple-add, bounds, weighted-equality, and signed-equation layers.
The final graph encoder was separately audited for its WLOG grouping, block
equations, AND gates, conditional-cardinality guards, and artifact hashes.

## Novelty and literature boundary

Behbahani--Lam showed that any order-three automorphism is fixed-point-free.
Crnković--Maksimović excluded automorphism groups of order 6 and 9 but retained
the pure order-three possibility. Cesarz--Woldar's 2025 survey/refinement
likewise lists the order-three possibility as unresolved. A bounded search
found no published exclusion of this `f=27` orbit-triangle stratum, but that
does not establish worldwide novelty or publication priority. The result is a
structural subcase, not a solution of the full prize problem.
