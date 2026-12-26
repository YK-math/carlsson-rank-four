module

public import CarlssonFour.Count
public import CarlssonFour.Jordan
public import CarlssonFour.ShapeModStep

@[expose] public section

/-! Sections 3 and 4. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

section
variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem ZSys.pr (hR' : ¬ IsField R) {p n : ℕ} (hp : 3 ≤ p)
    (P : ZSys R (IsLocalRing.maximalIdeal R) p n) : Pr n P.A0 P.B0 := by
  have hI : IsLocalRing.maximalIdeal R ≠ ⊥ :=
    fun h => hR' (IsLocalRing.isField_iff_maximalIdeal_eq.2 h)
  have hp0 : p - 1 ≠ 0 := by omega
  refine ⟨P.good hI hp, fun i j hij => ?_, fun i j hij => ?_⟩
  · rcases hij.lt_or_eq with h | rfl
    · simp [ZSys.A0, P.upA i j h]
    · obtain ⟨e, he⟩ := P.diagA j
      change (P.A j j).coeff 0 = 0
      rw [he]
      split_ifs <;> simp [Polynomial.coeff_X_pow, hp0.symm]
  · rcases hij.lt_or_eq with h | rfl
    · simp [ZSys.B0, P.upB i j h]
    · obtain ⟨e, he⟩ := P.diagB j
      change (P.B j j).coeff 0 = 0
      rw [he]
      split_ifs <;> simp [Polynomial.coeff_X_pow, hp0.symm]

theorem coeff_one_mul {p N : ℕ} (hp : 3 ≤ p) {A B : Matrix (Fin N) (Fin N) (Polynomial R)}
    (h : A * B = (Polynomial.X ^ p : Polynomial R) • 1) :
    (A.map fun f => f.coeff 0) * (B.map fun f => f.coeff 1) +
      (A.map fun f => f.coeff 1) * (B.map fun f => f.coeff 0) = 0 := by
  ext i j
  have h1 := congrArg (fun f : Polynomial R => f.coeff 1) (congrFun (congrFun h i) j)
  have hp1 : 1 ≠ p := by omega
  simp only [Matrix.mul_apply, Polynomial.finsetSum_coeff, Polynomial.mul_coeff_one,
    Finset.sum_add_distrib] at h1
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
  rw [h1]
  by_cases hij : i = j <;> simp [hij, Polynomial.coeff_X_pow, hp1]

theorem isUnit_sign (e : ℤˣ) : IsUnit ((e : ℤ) : R) := by
  simpa using e.isUnit.map (Int.castRingHom R)

theorem ZSys.sy (hR' : ¬ IsField R) {p : ℕ} (hp : 3 ≤ p)
    (P : ZSys R (IsLocalRing.maximalIdeal R) p 7) (h0 : Even (P.q 0)) :
    Sy P.A0 P.B0 P.L0 P.L1 P.q := by
  have hp1 : 1 ≠ p - 1 := by omega
  have hne : ∀ i, Odd (P.q i) → ¬ Even (P.q i) := fun i h => Int.not_even_iff_odd.2 h
  refine ⟨P.pr hR' hp, fun i j h => ?_, fun i j h => ?_, coeff_one_mul hp P.AB,
    coeff_one_mul hp P.BA, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_, h0⟩
  · simp [ZSys.L0, P.upA i j h]
  · simp [ZSys.L1, P.upB i j h]
  · obtain ⟨e, he⟩ := P.diagA i
    change IsUnit ((P.A i i).coeff 1)
    rw [he, ite_eq_left h]
    simpa using isUnit_sign (R := R) e
  · obtain ⟨e, he⟩ := P.diagA i
    change (P.A i i).coeff 1 = 0
    rw [he, ite_eq_right (hne i h)]
    simp [Polynomial.coeff_X_pow, hp1]
  · obtain ⟨e, he⟩ := P.diagB i
    change (P.B i i).coeff 1 = 0
    rw [he, ite_eq_left h]
    simp [Polynomial.coeff_X_pow, hp1]
  · obtain ⟨e, he⟩ := P.diagB i
    change IsUnit ((P.B i i).coeff 1)
    rw [he, ite_eq_right (hne i h)]
    simpa using isUnit_sign (R := R) e

end

theorem shape {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R] (hR : RingHyp R (IsLocalRing.maximalIdeal R))
  (hR' : ¬ IsField R) {p n : ℕ}
  (hp : 3 ≤ p) (P : ZSys R (IsLocalRing.maximalIdeal R) p n) (hn : 1 ≤ n) (hn7 : n ≤ 7)
  (h0 : ∀ i : Fin (2 * n), (i : ℕ) = 0 → Even (P.q i)) :
  ∃ h : n = 7, by subst h; exact Shape P.A0 P.L1 P.q := by
  have h7 : n = 7 := (P.pr hR' hp).n_eq hR hR' hn hn7
  refine ⟨h7, ?_⟩
  subst h7
  have h := P.sy hR' hp (h0 0 rfl)
  exact
    { col1 := h.pr.a1
      col2 := h.pr.a2 hR hR'
      extra := h.extra hR hR'
      corner := h.pr.corner hR hR'
      minors := fun i i' j j' hi hi' _ _ hj hj' => h.pr.minors hR hR' i i' j j' hi hi' hj hj'
      nonzero := h.pr.nonzero hR hR' }

end CarlssonFour
