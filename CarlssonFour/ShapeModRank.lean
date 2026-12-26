module

public import CarlssonFour.ShapeModPair

@[expose] public section

/-! Section 3: ranks of the first columns. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R]

theorem Im_mono {N : ℕ} (A : Matrix (Fin N) (Fin N) R) {j k : ℕ} (h : j ≤ k) : Im A j ≤ Im A k :=
  Submodule.map_mono (FF_mono h)

theorem finrank_span_one {N : ℕ} {v : Fin N → R} (hv : v ≠ 0) :
    Module.finrank R (Submodule.span R {v}) = 1 := by
  rw [← (LinearEquiv.toSpanNonzeroSingleton R (Fin N → R) v hv).finrank_eq,
    Module.finrank_self]

/-- the first `k` columns vanish iff `FF k ≤ ker` -/
theorem FF_le_ker {N : ℕ} {A : Matrix (Fin N) (Fin N) R} {k : ℕ}
    (h : ∀ i j : Fin N, (j : ℕ) < k → A i j = 0) : FF R N k ≤ LinearMap.ker A.mulVecLin := by
  refine FF_le fun j hj => ?_
  rw [LinearMap.mem_ker, mulVec_single']
  ext l
  exact h l j hj

theorem cols_of_FF_le_ker {N : ℕ} {A : Matrix (Fin N) (Fin N) R} {k : ℕ}
    (h : FF R N k ≤ LinearMap.ker A.mulVecLin) (i j : Fin N) (hj : (j : ℕ) < k) : A i j = 0 := by
  have := h (single_mem_FF hj 1)
  rw [LinearMap.mem_ker, mulVec_single'] at this
  exact congrFun this i

/-- `e₁` is in the saturation -/
theorem FF_one_le_satS {N : ℕ} {W : Submodule R (Fin N → R)} {w : Fin N → R} (hw : w ∈ W)
    (h0 : w ≠ 0) (h : w ∈ FF R N 1) : FF R N 1 ≤ satS W := by
  have h1 : ∀ i : Fin N, 1 ≤ (i : ℕ) → w i = 0 := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi0 : (i : ℕ) = 0 := by
    by_contra h2
    exact hi (h1 i (by omega))
  refine FF_le fun l hl => ⟨w i, hi, ?_⟩
  have hl : l = i := Fin.ext (by omega)
  subst hl
  convert hw using 1
  ext m
  by_cases hm : m = l
  · subst hm; simp
  · rw [h1 m (by have : (m : ℕ) ≠ l := fun h => hm (Fin.ext h)
                 omega)]
    simp [hm]

namespace Pr
variable {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
  (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R)

include hR hR'

theorem step1 (h : Pr n A B) (hn : 1 ≤ n) {b : ℕ} (hb : Cyc A b) : b + 5 ≤ n := by
  classical
  have hrk : ∀ m ≤ 2 * n, FF R (2 * n) m ≤ LinearMap.ker B.mulVecLin → m ≤ n := by
    intro m hm h1
    have := finrank_mono' h1
    rwa [finrank_FF hm, h.good.rkB] at this
  have hex : ∃ m, ¬ (FF R (2 * n) m ≤ LinearMap.ker B.mulVecLin) :=
    ⟨2 * n, fun h1 => by have := hrk _ le_rfl h1; omega⟩
  have hm := Nat.find_spec hex
  have hlt : ∀ k < Nat.find hex, FF R (2 * n) k ≤ LinearMap.ker B.mulVecLin :=
    fun k hk => not_not.1 (Nat.find_min hex hk)
  have hle : Nat.find hex ≤ 2 * n :=
    Nat.find_min' hex fun h1 => by have := hrk _ le_rfl h1; omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hm
    exact hm ((FF_mono (Nat.zero_le 1)).trans h.FF_one_le)
  rw [hk] at hm hle
  have hk1 : FF R (2 * n) k ≤ LinearMap.ker B.mulVecLin := hlt k (by omega)
  have hk0 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    exact hm h.FF_one_le
  have hkn := hrk k (by omega) hk1
  have hcol : ∃ i, B i ⟨k, by omega⟩ ≠ 0 := by
    by_contra h0
    push Not at h0
    refine hm (FF_le_ker fun i j hj => ?_)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact cols_of_FF_le_ker hk1 i j h1
    · have : j = ⟨k, by omega⟩ := Fin.ext h1
      rw [this]; exact h0 i
  have hIm : Im A (k + 2) ≤ FF R (2 * n) k := by
    refine Im_le _ fun i hi l hl => ?_
    rcases Nat.lt_or_ge l i with h1 | h1
    · obtain ⟨r, hr⟩ := hcol
      have hl' : l = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      have h2 : (B * A) r i = 0 := by rw [h.good.BA]; rfl
      rw [Matrix.mul_apply, Finset.sum_eq_single l] at h2
      · rw [hl'] at h2 ⊢
        exact (mul_eq_zero.1 h2).resolve_left hr
      · intro s _ hs
        rcases Nat.lt_or_ge s k with h3 | h3
        · rw [cols_of_FF_le_ker hk1 r s h3, zero_mul]
        · have : (s : ℕ) ≠ l := fun h => hs (Fin.ext h)
          rw [h.upA s i (Fin.le_def.2 (by omega)), mul_zero]
      · simp
    · exact h.upA l i h1
  rcases Nat.lt_or_ge (2 * n) (k + 2) with h1 | h1
  · have := h.count hR hn (j := 2 * n) le_rfl _
      (free_sat hR' (by omega) (sat_FF _ k) le_rfl (by rw [finrank_FF (by omega)]; omega)) hk1
      (FF_mono hk0) ((Im_mono A h1.le).trans hIm) hb
    rw [finrank_FF (by omega)] at this
    omega
  · have := h.count hR hn (j := k + 2) h1 _
      (free_sat hR' (by omega) (sat_FF _ k) le_rfl (by rw [finrank_FF (by omega)]; omega)) hk1
      (FF_mono hk0) hIm hb
    rw [finrank_FF (by omega)] at this
    omega

theorem step1' (h : Pr n A B) (hn : 1 ≤ n) {b : ℕ} (hb : CoCyc A b) : b + 5 ≤ n :=
  h.tr.step1 hR hR' hn hb.cyc

/-- `e₁` generically in the image, rank at most two -/
theorem countE (h : Pr n A B) (hn : 1 ≤ n) {j b : ℕ} (hj : j ≤ 2 * n)
    (h1 : FF R (2 * n) 1 ≤ satS (Im A j)) (h2 : Module.finrank R (Im A j) ≤ 2) (hb : Cyc A b) :
    j + b + 3 ≤ n + Module.finrank R (Im A j) := by
  have h3 := finrank_satS (Im A j)
  have := h.count hR hn hj (satS (Im A j)) (free_sat hR' (by omega) (sat_satS _) h1 (by omega))
    (satS_le (sat_ker _) (h.Im_le_ker j)) h1 (le_satS _) hb
  omega

theorem countK (h : Pr n A B) (hn : 1 ≤ n) {j : ℕ} (hj : j + 1 ≤ 2 * n) (hj1 : 1 ≤ j)
    (hf : Module.Free R (Kf A j)) :
    j + 5 ≤ n + Module.finrank R (Kf A j) := by
  have := h.symm.count hR hn hj (Kf A j) hf inf_le_right (le_inf (FF_mono hj1) h.symm.FF_one_le)
    (h.symm.Im_le_Kf j) (h.symm.cyc_one hn)
  omega

theorem rank5_le (h : Pr n A B) (hn : 3 ≤ n) (hn7 : n ≤ 7) : Module.finrank R (Im A 5) ≤ 2 := by
  by_contra h0
  have h1 := rank_add A (show 5 ≤ 2 * n by omega)
  have := h.countK hR hR' (by omega) (j := 5) (by omega) (by omega)
    (free_sat hR' (k := 1) (by omega) (sat_Kf A 5) (le_inf (FF_mono (by omega)) h.symm.FF_one_le)
      (by omega))
  omega

theorem col1_mem (h : Pr n A B) (i : Fin (2 * n)) (hi : (i : ℕ) = 1) :
    A.col i ∈ FF R (2 * n) 1 := fun l hl => h.upA l i (Fin.le_def.2 (by omega))

theorem count5 (h : Pr n A B) (hn : 3 ≤ n) (hn7 : n ≤ 7) {b : ℕ} (hb : Cyc A b)
    (hw : ∃ w ∈ Im A 5, w ≠ 0 ∧ w ∈ FF R (2 * n) 1) : b + 6 ≤ n := by
  obtain ⟨w, h1, h2, h3⟩ := hw
  have h4 := h.rank5_le hR hR' hn hn7
  have := h.countE hR hR' (by omega) (j := 5) (by omega) (FF_one_le_satS h1 h2 h3) h4 hb
  omega

theorem n_eq (h : Pr n A B) (hn : 1 ≤ n) (hn7 : n ≤ 7) : n = 7 := by
  have h1 := h.step1 hR hR' hn (h.cyc_one hn)
  by_contra h7
  have hn6 : n = 6 := by omega
  have hc : A.col ⟨1, by omega⟩ ≠ 0 := by
    intro h2
    have : CoCyc A 2 := coCyc_cols (by omega) fun i j hj => by
      rcases Nat.lt_or_ge j 1 with h3 | h3
      · exact h.upA _ _ (Fin.le_def.2 (by omega))
      · have : j = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; exact congrFun h2 i
    have := h.step1' hR hR' hn this
    omega
  have := h.count5 hR hR' (by omega) hn7 (h.cyc_one hn)
    ⟨_, col_mem_Im A (by simp), hc, h.col1_mem hR hR' _ rfl⟩
  omega

end Pr

namespace Pr
variable {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
  (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R)

theorem col01 (h : Pr 7 A B) (h0 : A 0 1 = 0) (i j : Fin (2 * 7)) (hj : (j : ℕ) < 2) :
    A i j = 0 := by
  rcases Nat.lt_or_ge j 1 with h3 | h3
  · exact h.upA _ _ (Fin.le_def.2 (by omega))
  · have : j = 1 := Fin.ext (by change (j : ℕ) = 1; omega)
    subst this
    by_cases hi : i = 0
    · rw [hi, h0]
    · refine h.upA _ _ (Fin.le_def.2 ?_)
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      change 1 ≤ (i : ℕ); omega

include hR hR'

theorem seven_a (h : Pr 7 A B) (h0 : A 0 1 ≠ 0) : ¬ Cyc A 2 := by
  intro hb
  have := h.count5 hR hR' (by omega) le_rfl hb
    ⟨_, col_mem_Im A (i := 1) (by decide), fun h1 => h0 (congrFun h1 0), h.col1_mem hR hR' _ rfl⟩
  omega

theorem seven_b (h : Pr 7 A B) (h0 : A 0 1 ≠ 0) : A 12 13 ≠ 0 := by
  intro h1
  refine h.seven_a hR hR' h0 ?_
  have := (coCyc_cols (by omega) (h.tr.col01 (h0 := h1))).cyc
  rwa [TR_TR] at this

theorem col3 (h : Pr 7 A B) (h0 : A 0 1 = 0) : A.col 2 ≠ 0 := by
  intro h2
  have : CoCyc A 3 := coCyc_cols (by omega) fun i j hj => by
    rcases Nat.lt_or_ge j 2 with h3 | h3
    · exact h.col01 h0 i j h3
    · have : j = 2 := Fin.ext (by change (j : ℕ) = 2; omega)
      rw [this]; exact congrFun h2 i
  have := h.step1' hR hR' (by omega) this
  omega

theorem col1_ne (h : Pr 7 A B) : A 0 1 ≠ 0 := by
  intro h0
  have hcor : A 12 13 = 0 := by
    by_contra h1
    exact h.tr.seven_b hR hR' h1 h0
  have hb : Cyc A 2 := by
    have := (coCyc_cols (by omega) (h.tr.col01 (h0 := hcor))).cyc
    rwa [TR_TR] at this
  have hc3 := h.col3 hR hR' h0
  have hm3 : A.col 2 ∈ Im A 5 := col_mem_Im A (i := 2) (by decide)
  have hF : A.col 2 ∈ FF R (2 * 7) 2 := h.Im_le_FF 2 (col_mem_Im A (i := 2) (by decide))
  have hB : B 0 1 = 0 := by
    by_contra hB
    have h12 : A 1 2 = 0 := by
      have h2 : (B * A) 0 2 = 0 := by rw [h.good.BA]; rfl
      rw [Matrix.mul_apply, Finset.sum_eq_single 1] at h2
      · exact (mul_eq_zero.1 h2).resolve_left hB
      · intro s _ hs
        rcases Nat.lt_or_ge s 1 with h3 | h3
        · rw [h.upB _ _ (Fin.le_def.2 (by omega)), zero_mul]
        · have : (s : ℕ) ≠ 1 := fun h => hs (Fin.ext h)
          rw [h.upA s 2 (Fin.le_def.2 (by change 2 ≤ (s : ℕ); omega)), mul_zero]
      · simp
    have := h.count5 hR hR' (by omega) le_rfl hb ⟨_, hm3, hc3, fun l hl => by
      by_cases hl1 : l = 1
      · subst hl1; exact h12
      · have : (l : ℕ) ≠ 1 := fun h => hl1 (Fin.ext h)
        exact hF l (by omega)⟩
    omega
  have hFB : FF R (2 * 7) 2 ≤ LinearMap.ker B.mulVecLin := FF_le_ker (h.symm.col01 hB)
  have hFA : FF R (2 * 7) 2 ≤ LinearMap.ker A.mulVecLin := FF_le_ker (h.col01 h0)
  have h5 : 2 ≤ Module.finrank R (Im A 5) := by
    by_contra h5
    have h6 : Im A 5 ≤ FF R (2 * 7) 2 := by
      have h7 : Submodule.span R {A.col 2} ≤ Im A 5 := by simpa using hm3
      refine (le_satS_of_finrank h7 ?_).trans (satS_le (sat_FF _ _) (by simpa using hF))
      rw [finrank_span_one hc3]
      omega
    have := h.count hR (by omega) (j := 5) (by omega) _
      (free_sat hR' (by omega) (sat_FF _ 2) le_rfl (by rw [finrank_FF (by omega)]; omega)) hFB
      (FF_mono (by omega)) h6 hb
    rw [finrank_FF (by omega)] at this
    omega
  have h6 : 3 ≤ Module.finrank R (Im A 6) := by
    by_contra h6
    have h7 : Im A 6 ≤ Kf B 4 :=
      (le_satS_of_finrank (Im_mono A (by omega : 5 ≤ 6)) (by omega)).trans
        (satS_le (sat_Kf B 4) (h.Im_le_Kf 4))
    have h8 : 1 ≤ Module.finrank R (Im B 4) := by
      have h9 : B.col 2 ∈ Im B 4 := col_mem_Im B (i := 2) (by decide)
      have h10 : Submodule.span R {B.col 2} ≤ Im B 4 := by simpa using h9
      have := finrank_mono' h10
      rwa [finrank_span_one (h.symm.col3 hR hR' hB)] at this
    have h9 := rank_add B (show 4 ≤ 2 * 7 by omega)
    have := h.count hR (by omega) (j := 6) (by omega) _
      (free_sat hR' (k := 2) (by omega) (sat_Kf B 4) (le_inf (FF_mono (by omega)) hFB) (by omega))
      inf_le_right (le_inf (FF_mono (by omega)) h.FF_one_le) h7 hb
    omega
  have h9 := rank_add A (show 6 ≤ 2 * 7 by omega)
  have := h.countK hR hR' (by omega) (j := 6) (by omega) (by omega)
      (free_sat hR' (k := 2) (by omega) (sat_Kf A 6) (le_inf (FF_mono (by omega)) hFA) (by omega))
  omega

theorem corner (h : Pr 7 A B) : A 12 13 ≠ 0 := h.tr.col1_ne hR hR'

theorem not_coCyc (h : Pr 7 A B) : ¬ CoCyc A 2 := fun hb =>
  h.tr.seven_a hR hR' (h.tr.col1_ne hR hR') hb.cyc

theorem e1_sat (h : Pr 7 A B) {j : ℕ} (hj : 2 ≤ j) : FF R (2 * 7) 1 ≤ satS (Im A j) :=
  FF_one_le_satS (col_mem_Im A (i := 1) (by change 1 < j; omega))
    (fun h1 => h.col1_ne hR hR' (congrFun h1 0)) (h.col1_mem hR hR' _ rfl)

theorem rank5 (h : Pr 7 A B) : Module.finrank R (Im A 5) = 2 := by
  have h1 := h.rank5_le hR hR' (by omega) le_rfl
  have := h.countE hR hR' (by omega) (j := 5) (by omega) (h.e1_sat hR hR' (by omega)) h1
    (h.cyc_one (by omega))
  omega

theorem rank6 (h : Pr 7 A B) : 3 ≤ Module.finrank R (Im A 6) := by
  by_contra h1
  have := h.countE hR hR' (by omega) (j := 6) (by omega) (h.e1_sat hR hR' (by omega)) (by omega)
    (h.cyc_one (by omega))
  omega

theorem not_free (h : Pr 7 A B) : ¬ Module.Free R (Kf A 5) := by
  intro hf
  have h1 := rank_add A (show 5 ≤ 2 * 7 by omega)
  have h2 := rank_add A (show 6 ≤ 2 * 7 by omega)
  have h3 := h.rank5 hR hR'
  have h4 := h.rank6 hR hR'
  have h5 : Kf A 5 = Kf A 6 := by
    have h6 : Kf A 5 ≤ Kf A 6 := inf_le_inf_right _ (FF_mono (by omega))
    exact le_antisymm h6
      ((le_satS_of_finrank h6 (by omega)).trans (satS_le (sat_Kf A 5) le_rfl))
  rw [h5] at hf
  have := h.countK hR hR' (by omega) (j := 6) (by omega) (by omega) hf
  omega

end Pr

end CarlssonFour
