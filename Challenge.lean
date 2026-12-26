module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# The algebraic Carlsson conjecture in rank four at odd primes

Let `k` be a field of odd characteristic `p` and let `E = (ℤ/p)^4`. A bounded complex of finitely
generated free `k[E]`-modules with nonzero homology has total homology of dimension at least
`16 = 2 ^ 4` over `k`.

The group `E` is written multiplicatively, `C.X i` is the module in degree `i`, and
`C.homology i` is the cohomology in degree `i`. It is a vector space over `k` by restriction of
scalars. The sum over all integers is a finite sum, because the complex is bounded.
-/

open Module CategoryTheory
open scoped ModuleCat

namespace CarlssonFour

universe u v

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Rank four, `p` odd.** Let `k` be a field of odd characteristic `p` and `E = (ℤ/p)^4`.
A bounded complex of finitely generated free `k[E]`-modules which is not acyclic has total
homology of dimension at least `16 = 2 ^ 4` over `k`. -/
theorem sixteen_le_total_homology (hp : p ≠ 2)
    (C : CochainComplex (ModuleCat.{v} (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p)))) ℤ)
    (hfree : ∀ i, Module.Free (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p))) (C.X i))
    (hfin : ∀ i, Module.Finite (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p))) (C.X i))
    (hbdd : {i | ¬ Limits.IsZero (C.X i)}.Finite)
    (hne : ∃ i, ¬ Limits.IsZero (C.homology i)) :
    16 ≤ ∑ᶠ i, finrank k (C.homology i) := by
  sorry

end CarlssonFour
