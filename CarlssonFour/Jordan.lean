module

public import CarlssonFour.JordanAux2

@[expose] public section

/-! Lengths and ranks from the matrix factorisation. -/

open Matrix

namespace CarlssonFour

universe u

theorem sum_balanced {n p : ℕ} (hp : 1 ≤ p) (q : Fin (2 * n) → ℤ)
    (h : (Finset.univ.filter fun i => Even (q i)).card = n) :
    ∑ i, (if Even (q i) then 1 else p - 1) = p * n ∧
    ∑ i, (if Even (q i) then p - 1 else 1) = p * n := by
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
    (fun i => Even (q i))
  rw [h, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter fun i => ¬ Even (q i)).card = n := by omega
  obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, h, h3, smul_eq_mul]
  constructor <;> simp <;> ring

theorem ZSys.good {R : Type u} [CommRing R] [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) {p n : ℕ}
  (hp : 3 ≤ p) (P : ZSys R I p n) : Good R I n P.A0 P.B0 := by
  have hp1 : 1 ≤ p := by omega
  have hT : ∀ {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial R)},
      A * B = (Polynomial.X ^ p : Polynomial R) • 1 →
        Bᵀ * Aᵀ = (Polynomial.X ^ p : Polynomial R) • 1 := by
    intro A B h
    rw [← transpose_mul, h, transpose_smul, transpose_one]
  have h0 : ∀ {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial R)},
      A * B = (Polynomial.X ^ p : Polynomial R) • 1 → c0 A * c0 B = 0 := by
    intro A B h
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← lo_cv (Pi.single i 1), ← lo_mul, ← lo_mul, mv h,
      show p = (p - 1) + 1 by omega, pow_succ', mul_smul, lo_X, zero_mulVec]
  obtain ⟨hs1, hs2⟩ := sum_balanced hp1 P.q P.balanced
  have dA : ∀ i, ∃ e : ℤˣ, P.A i i =
      (e : ℤ) • Polynomial.X ^ (if Even (P.q i) then 1 else p - 1) := by
    intro i
    obtain ⟨e, he⟩ := P.diagA i
    exact ⟨e, by rw [he]; split_ifs <;> simp⟩
  have dB : ∀ i, ∃ e : ℤˣ, P.B i i =
      (e : ℤ) • Polynomial.X ^ (if Even (P.q i) then p - 1 else 1) := by
    intro i
    obtain ⟨e, he⟩ := P.diagB i
    exact ⟨e, by rw [he]; split_ifs <;> simp⟩
  have hb : Function.Injective (fun i : Fin (2 * n) => (i : ℕ)) := Fin.val_injective
  have hb' : Function.Injective (fun i : Fin (2 * n) => 2 * n - (i : ℕ)) := by
    intro i j h
    ext
    have h : 2 * n - (i : ℕ) = 2 * n - (j : ℕ) := h
    omega
  have uA := finrank_ker_ge hp1 P.AB hb (fun i j h => P.upA i j h) dA hs1
  have uB := finrank_ker_ge hp1 P.BA hb (fun i j h => P.upB i j h) dB hs2
  have uAt := finrank_ker_ge (A := P.Aᵀ) hp1 (hT P.BA) hb'
    (fun i j h => P.upA j i (Fin.lt_def.2 (by
      have h : 2 * n - (j : ℕ) < 2 * n - (i : ℕ) := h
      omega))) dA hs1
  have uBt := finrank_ker_ge (A := P.Bᵀ) hp1 (hT P.AB) hb'
    (fun i j h => P.upB j i (Fin.lt_def.2 (by
      have h : 2 * n - (j : ℕ) < 2 * n - (i : ℕ) := h
      omega))) dB hs2
  obtain ⟨N, hN⟩ := P.tors
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).1 (pow_ne_zero N hI : I ^ N ≠ ⊥)
  obtain ⟨⟨G1, G1', e1⟩, ⟨G2, G2', e2⟩⟩ := hN r hr
  have l1 := finrank_ker_le hr0 e2
  have e3 := congrArg transpose e2
  rw [transpose_add, transpose_mul, transpose_mul, transpose_smul, transpose_one, add_comm] at e3
  have l2 := finrank_ker_le hr0 e3
  change n ≤ Module.finrank R (LinearMap.ker (P.A0).mulVecLin) at uA
  change n ≤ Module.finrank R (LinearMap.ker (P.B0).mulVecLin) at uB
  change n ≤ Module.finrank R (LinearMap.ker (P.A0ᵀ).mulVecLin) at uAt
  change n ≤ Module.finrank R (LinearMap.ker (P.B0ᵀ).mulVecLin) at uBt
  change Module.finrank R (LinearMap.ker (P.A0).mulVecLin) +
    Module.finrank R (LinearMap.ker (P.B0).mulVecLin) ≤ _ at l1
  change Module.finrank R (LinearMap.ker (P.B0ᵀ).mulVecLin) +
    Module.finrank R (LinearMap.ker (P.A0ᵀ).mulVecLin) ≤ _ at l2
  exact
    { AB := h0 P.AB
      BA := h0 P.BA
      memA := P.memA
      memB := P.memB
      tors := P.tors
      rkA := by omega
      rkB := by omega
      rkAt := by omega
      rkBt := by omega
      len := len_eq hp1 P.AB P.BA
      lenT := len_eq hp1 (hT P.BA) (hT P.AB) }

end CarlssonFour
