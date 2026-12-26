# The algebraic Carlsson conjecture in rank four at odd primes

A Lean 4 proof of the algebraic form of Carlsson's conjecture for the group `(ℤ/p)⁴`, where `p` is an odd
prime.

## Result

**Theorem** (`CarlssonFour.sixteen_le_total_homology`). Let `k` be a field of odd characteristic `p` and
let `E = (ℤ/p)⁴`. Let `C` be a bounded complex of finitely generated free `k[E]`-modules with nonzero
homology. Then the total dimension of the homology of `C` over `k` is at least `16 = 2⁴`.

If `E` acts freely on a nonempty finite CW complex `X`, permuting the cells, then the cellular cochains of
`X` with coefficients in `k` form such a complex, so the total dimension of `H*(X; k)` is at least 16. This
consequence is not formalized.

## Relation to earlier work

- **Q. Peng and P. Wu** announced the bound 16 in rank four at all odd primes before this work, in
  *The Mod-p Toral Rank Conjecture and Carlsson's Conjecture in Rank Four*
  ([repository](https://github.com/zxcipo753/carlsson-conjecture-mod-p-toral-rank-four), version 1.0.0 of
  12 December 2026). Priority for the result belongs to them. Their Theorem C concerns spaces. A remark near
  the end of their version 3.1.0 says that one section gives a proof without products for all odd primes, and
  that argument may also cover algebraic complexes. The theorem here is stated for algebraic complexes. The
  AI-generated note from which this work started does not cite their preprint; whether the AI system had
  seen it is not known. Both proofs use matrices over a polynomial ring that are triangular in two
  alternating periods. The preprint was read here for comparison. It is not formalized.
- **K. VandeBogert** proved the conjecture in characteristic two
  ([arXiv:2607.22844](https://arxiv.org/abs/2607.22844)). The case `p = 2` is not treated here.
- **S. B. Iyengar and M. E. Walker** showed that the algebraic form fails at odd primes in every rank at
  least 8 ([doi:10.4310/ACTA.2018.v221.n1.a4](https://doi.org/10.4310/ACTA.2018.v221.n1.a4)).

A limited search in December 2026 found no earlier Lean formalization of this theorem.

## Statement in Lean

| Lean | Meaning |
|---|---|
| `Multiplicative (Fin 4 → ZMod p)` | the group `(ℤ/p)⁴`, written multiplicatively |
| `MonoidAlgebra k G` | the group algebra `k[G]` |
| `CochainComplex (ModuleCat A) ℤ` | complexes of `A`-modules indexed by the integers |
| `{i \| ¬ IsZero (C.X i)}.Finite` | the complex is bounded |
| `∑ᶠ i, finrank k (C.homology i)` | the total dimension of the homology over `k` |

The statement uses only definitions from Mathlib.

## Method

Suppose that the total dimension `h` is positive and less than 16. Let `S = k[c₁, …, c₄]`, let `m` be the
ideal of the variables, and let `z = Σ c_j (g_j - 1)`, so that `z^p = 0`.

- **Two periods.** Apply `z` and `z^(p-1)` alternately, add the differential of `C`, and contract to the
  homology of `C`. This gives square matrices `A` and `B` of size `h` over `S` with `AB = BA = 0`. They are
  homogeneous, strictly triangular in the same order, and exact away from `m`. The Euler characteristic
  shows that `h = 2n` with `n ≤ 7`. (`Period*.lean`, `Graded.lean`)
- **Lengths and ranks.** The two homology modules `ker A / im B` and `ker B / im A` have the same finite
  length, and all kernels have rank `n`. (`Jordan*.lean`)
- **Counting columns.** Over the localization of `S` at `m`, a comparison of lengths of `Ext` modules bounds
  the number of columns that can be mapped into a small free submodule. The bound forces `n = 7` and a fixed
  shape of both matrices. (`Count*.lean`, `ShapeMod*.lean`)
- **Four generators.** The shape at the two ends shows that both homology modules are, up to a shift,
  `S/J` for one ideal `J` with four homogeneous generators. (`FourGen*.lean`, `Assemble.lean`)
- **Contradiction.** Four successive mapping cones, built from the Koszul complex on the four generators of
  `J`, make the two-periodic complex acyclic. Modulo `m` they give an injective linear map from a space of
  dimension 30 into a space of dimension 28. (`Koszul*.lean`)

The proof uses modules, matrices, and `Ext` groups only. The informal proof from which the work started uses
vector bundles on projective space and a spectral sequence. The formal proof replaces both.

## What is not formalized

- The statement for spaces.
- The case `p = 2`, and ranks other than four.

## Files

- `Challenge.lean`: the statement, for reading.
- `Solution.lean`: the same statement, proved from the development.
- `CarlssonFour/`: the development, using only Mathlib. `Defs.lean` contains the auxiliary definitions, and
  `Main.lean` contains the theorem.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorem and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) simplified and reorganized the proof, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
