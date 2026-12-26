module

public import CarlssonFour.PeriodAux3

@[expose] public section

/-! Euler characteristic. -/

open Matrix

set_option linter.unusedSectionVars false

namespace CarlssonFour.Per

universe u
variable {k : Type u} [Field k] {p : ℕ}

section Rank
variable {α : Type} [Fintype α] [DecidableEq α]

theorem rank_add_idem {A B : Matrix α α k} (hA : A * A = A) (hB : B * B = B) (hAB : A * B = 0)
    (hBA : B * A = 0) : (A + B).rank = A.rank + B.rank := by
  have h1 : LinearMap.range (A + B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [mulVecLin_apply, add_mulVec]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨A *ᵥ x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, add_mul, hA, hBA, add_zero]
      · rintro _ ⟨x, rfl⟩
        refine ⟨B *ᵥ x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, add_mul, hB, hAB, zero_add]
  have h2 : LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    rw [mulVecLin_apply, mulVecLin_apply] at hy
    rw [mulVecLin_apply, ← hA, ← mulVec_mulVec, ← hy, mulVec_mulVec, hAB, zero_mulVec]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
    (LinearMap.range B.mulVecLin)
  rw [h2, finrank_bot, add_zero, ← h1] at h3
  rwa [finrank_range_mulVecLin, finrank_range_mulVecLin, finrank_range_mulVecLin] at h3

theorem rank3 {e A B C : Matrix α α k} (he : e * e = e) (h : A + B + C = 1) (AB : A * B = 0)
    (BA : B * A = 0) (AC : A * C = 0) (CA : C * A = 0) (BC : B * C = 0) (CB : C * B = 0)
    (eA : e * A = A * e) (eB : e * B = B * e) (eC : e * C = C * e) :
    e.rank = (e * A).rank + (e * B).rank + (e * C).rank := by
  have iA : A * A = A := by
    have : A * (A + B + C) = A := by rw [h, mul_one]
    rwa [mul_add, mul_add, AB, AC, add_zero, add_zero] at this
  have iB : B * B = B := by
    have : B * (A + B + C) = B := by rw [h, mul_one]
    rwa [mul_add, mul_add, BA, BC, zero_add, add_zero] at this
  have iC : C * C = C := by
    have : C * (A + B + C) = C := by rw [h, mul_one]
    rwa [mul_add, mul_add, CA, CB, zero_add, zero_add] at this
  have sw : ∀ {X Y : Matrix α α k}, e * X = X * e → (e * X) * (e * Y) = e * (X * Y) := by
    intro X Y hX
    rw [mul_assoc, ← mul_assoc X, ← hX, mul_assoc e X, ← mul_assoc e e, he]
  have h1 : e = (e * A + e * B) + e * C := by rw [← mul_add, ← mul_add, h, mul_one]
  conv_lhs => rw [h1]
  rw [rank_add_idem, rank_add_idem]
  · rw [sw eA, iA]
  · rw [sw eB, iB]
  · rw [sw eA, AB, mul_zero]
  · rw [sw eB, BA, mul_zero]
  · simp only [add_mul, mul_add, sw eA, sw eB, iA, iB, AB, BA, mul_zero, add_zero, zero_add]
  · rw [sw eC, iC]
  · simp only [add_mul, sw eA, sw eB, AC, BC, mul_zero, add_zero]
  · simp only [mul_add, sw eC, CA, CB, mul_zero, add_zero]

theorem rank_le_of {β γ : Type} [Fintype β] [Fintype γ] {M : Matrix α β k} {N : Matrix β γ k}
    {L : Matrix γ α k} : (M * N * L).rank ≤ N.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem rank_Ev (q : α → ℤ) :
    (Ev k q).rank = (Finset.univ.filter fun a => Even (q a)).card := by
  classical
  rw [Ev, rank_diagonal, Fintype.card_subtype]
  congr 1; ext a; simp

theorem rank_Od (q : α → ℤ) :
    (Od k q).rank = (Finset.univ.filter fun a => ¬ Even (q a)).card := by
  classical
  rw [Od, rank_diagonal, Fintype.card_subtype]
  congr 1; ext a; simp

theorem dvd_card {n : ℕ} (q : α → ℤ) (h : ∀ r : ℤ, n ∣ (Finset.univ.filter fun a => q a = r).card)
    (P : ℤ → Prop) [DecidablePred P] : n ∣ (Finset.univ.filter fun a => P (q a)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ.image q)
    (fun a _ => Finset.mem_coe.2 (Finset.mem_image_of_mem q (Finset.mem_univ a)))]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases hr : P r
  · convert h r using 2
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
  · rw [Finset.card_eq_zero.2]
    · exact dvd_zero _
    · ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; exact hr (h2 ▸ h1)

end Rank

theorem Con.balanced {X : FinData k p} {m : ℕ} (C : Con X m) (hp : 3 ≤ p) (hm : m < 16) :
    ∃ n, m = 2 * n ∧ (Finset.univ.filter fun i => Even (C.q' i)).card = n := by
  classical
  have hd : Deg X.q X.q 1 X.d := X.d_deg
  have dd := X.d_sq
  obtain ⟨⟨e1, e2⟩, -⟩ := (show _ ∧ _ from ⟨hd.ev.2 (by simp), trivial⟩)
  obtain ⟨e3, e4⟩ := C.dH.ev.2 (by simp)
  obtain ⟨e5, e6⟩ := C.dj.ev.1 (by simp)
  obtain ⟨e7, e8⟩ := C.dr.ev.1 (by simp)
  have c := C.ctr
  have hs : C.j * C.r + X.d * C.H + C.H * X.d = 1 := by rw [c.hom]; abel
  have dHd : X.d * C.H * X.d = X.d := by
    have : X.d * (C.j * C.r + X.d * C.H + C.H * X.d) = X.d := by rw [hs, mul_one]
    rw [mul_add, mul_add, ← Matrix.mul_assoc, c.dj, ← mul_assoc, dd, ← mul_assoc] at this
    simpa using this
  have HdH : C.H * X.d * C.H = C.H := by
    have : C.H * (C.j * C.r + X.d * C.H + C.H * X.d) = C.H := by rw [hs, mul_one]
    rw [mul_add, mul_add, ← Matrix.mul_assoc, c.Hj, ← mul_assoc, ← mul_assoc, c.HH] at this
    simpa using this
  have z1 : C.j * C.r * (X.d * C.H) = 0 := by
    rw [← mul_assoc, Matrix.mul_assoc C.j, c.rd]; simp
  have z2 : X.d * C.H * (C.j * C.r) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ C.H, c.Hj]; simp
  have z3 : C.j * C.r * (C.H * X.d) = 0 := by
    rw [← mul_assoc, Matrix.mul_assoc C.j, c.rH]; simp
  have z4 : C.H * X.d * (C.j * C.r) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ X.d, c.dj]; simp
  have z5 : X.d * C.H * (C.H * X.d) = 0 := by
    rw [mul_assoc, ← mul_assoc C.H, c.HH]; simp
  have z6 : C.H * X.d * (X.d * C.H) = 0 := by
    rw [mul_assoc, ← mul_assoc X.d, dd]; simp
  have S := sg k X.q
  have r1 := rank3 (e := Ev k X.q) S.EE hs z1 z2 z3 z4 z5 z6
    (by rw [← Matrix.mul_assoc, e5, Matrix.mul_assoc, e7, Matrix.mul_assoc])
    (by rw [← mul_assoc, e1, mul_assoc, e4, mul_assoc])
    (by rw [← mul_assoc, e3, mul_assoc, e2, mul_assoc])
  have r2 := rank3 (e := Od k X.q) S.OO hs z1 z2 z3 z4 z5 z6
    (by rw [← Matrix.mul_assoc, e6, Matrix.mul_assoc, e8, Matrix.mul_assoc])
    (by rw [← mul_assoc, e2, mul_assoc, e3, mul_assoc])
    (by rw [← mul_assoc, e4, mul_assoc, e1, mul_assoc])
  have key : ∀ {e o : Matrix X.ι X.ι k}, e * X.d = X.d * o → o * C.H = C.H * e →
      (e * (X.d * C.H)).rank = (o * (C.H * X.d)).rank := by
    intro e o h1 h2
    apply le_antisymm
    · have : e * (X.d * C.H) = X.d * (o * (C.H * X.d)) * C.H := by
        conv_lhs => rw [← dHd]
        simp only [← mul_assoc, h1]
      rw [this]; exact rank_le_of
    · have : o * (C.H * X.d) = C.H * (e * (X.d * C.H)) * X.d := by
        conv_lhs => rw [← HdH]
        simp only [← mul_assoc, h2]
      rw [this]; exact rank_le_of
  have key2 : ∀ {e : Matrix X.ι X.ι k} {e' : Matrix (Fin m) (Fin m) k}, e * C.j = C.j * e' →
      (e * (C.j * C.r)).rank = e'.rank := by
    intro e e' h
    apply le_antisymm
    · rw [← Matrix.mul_assoc, h]; exact rank_le_of
    · have : e' = C.r * (e * (C.j * C.r)) * C.j := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc C.j, c.rj, Matrix.mul_one, h,
          ← Matrix.mul_assoc, c.rj, Matrix.one_mul]
      conv_lhs => rw [this]
      exact rank_le_of
  rw [key e1 e4, key2 e5, rank_Ev, rank_Ev] at r1
  rw [key e2 e3, key2 e6, rank_Od, rank_Od] at r2
  have d1 := dvd_card X.q X.card_dvd (fun r => Even r)
  have d2 := dvd_card X.q X.card_dvd (fun r => ¬ Even r)
  have t := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => Even (C.q' i))
  rw [Finset.card_univ, Fintype.card_fin] at t
  have hp4 : 81 ≤ p ^ 4 := by
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ p ^ 4 := Nat.pow_le_pow_left hp 4
  have := (Nat.modEq_zero_iff_dvd.2 d1).trans (Nat.modEq_zero_iff_dvd.2 d2).symm
  rw [r1, r2] at this
  refine ⟨_, ?_, rfl⟩
  have h3 : (Finset.univ.filter fun i => Even (C.q' i)).card =
      (Finset.univ.filter fun i => ¬ Even (C.q' i)).card := by
    refine Nat.ModEq.eq_of_lt_of_lt (m := p ^ 4) ?_ (by omega) (by omega)
    set A := (Ev k X.q * (C.H * X.d)).rank
    set B := (Od k X.q * (C.H * X.d)).rank
    rw [add_assoc, add_assoc, add_comm A B] at this
    exact Nat.ModEq.add_right_cancel' _ this
  omega

end CarlssonFour.Per
