module

public import CarlssonFour.Homol
public import CarlssonFour.ReflMod
public import CarlssonFour.FourGenMain

@[expose] public section

/-! Section 5. -/

open Matrix

namespace CarlssonFour

universe u

/-- Section 5 -/
theorem fourGen {K : Type u} [Field K] {p : ℕ} (hp : 3 ≤ p) (P : PerSys K p 7)
  (hG : Good (S K) (mm K) 7 P.A0 P.B0)
  (h : Shape P.A0 P.L1 P.q) :
  (∃ f : Fin 4 → S K, ∀ a : S K, a • (Pi.single 0 1 : Fin 14 → S K) ∈ LinearMap.range P.A0.mulVecLin ↔
      a ∈ Ideal.span (Set.range f)) ∧
  LinearMap.ker P.B0.mulVecLin = LinearMap.range P.A0.mulVecLin ⊔ Submodule.span (S K) {Pi.single 0 1}
  := by
  obtain ⟨m, hm, hodd, hx⟩ := h.extra
  obtain ⟨N, hN⟩ := hG.tors
  have hom1 : ∀ a, P.om 1 a = P.om (-1) a - p := fun a => by
    have := P.om_per (-1) a; rwa [show (-1 : ℤ) + 2 = 1 by norm_num] at this
  have upA : ∀ i j, j ≤ i → P.A0 i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · simp [ZSys.A0, P.upA i j hlt]
    · obtain ⟨e, he⟩ := P.diagA j
      have : ¬ (0 = p - 1) := by omega
      simp only [ZSys.A0, Matrix.map_apply, he]
      split_ifs <;> simp [Polynomial.coeff_X_pow, this]
  have upB : ∀ i j, j ≤ i → P.B0 i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · simp [ZSys.B0, P.upB i j hlt]
    · obtain ⟨e, he⟩ := P.diagB j
      have : ¬ (0 = p - 1) := by omega
      simp only [ZSys.B0, Matrix.map_apply, he]
      split_ifs <;> simp [Polynomial.coeff_X_pow, this]
  obtain ⟨e, he⟩ := P.diagB m
  have hvm : P.L1 m m = ((e : ℤ) : S K) := by
    simp only [ZSys.L1, Matrix.map_apply, he, ite_eq_right (Int.not_even_iff_odd.2 hodd)]
    simp
  refine main14 P.A0 P.B0 (P.om 0) (P.om (-1)) p (fun a b => ?_) P.homB P.om_lt hG.AB hG.BA
    ⟨N, fun r hr => (hN r hr).2⟩ ⟨N, fun r hr => (hN r hr).1⟩ hG.rkA upA upB h.col1 h.col2
    h.corner h.minors h.nonzero m hm (fun a => P.L1 a m) (fun i hi => hx i hi) (fun a => ?_)
    ((e : ℤ) : S K) ?_
  · rw [← hom1]; exact P.homA a b
  · have h1 := P.homB1 a m
    rw [P.om_odd m hodd] at h1
    have e1 : P.om 0 m - P.om 0 a = P.om 0 m + 1 - P.om 0 a - 1 := by ring
    rw [e1]; exact h1
  · show ((e : ℤ) : S K) * P.L1 m m = 1
    rw [hvm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

end CarlssonFour
