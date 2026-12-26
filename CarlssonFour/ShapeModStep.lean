module

public import CarlssonFour.ShapeModRank

@[expose] public section

/-! Section 4: parities. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R]

theorem sum5 {M : Type*} [AddCommMonoid M] (f : Fin (2 * 7) → M) (h : ∀ i, 5 ≤ i → f i = 0) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h1 : ∀ i : Fin (2 * 7), i ∉ ({0, 1, 2, 3, 4} : Finset (Fin (2 * 7))) → 5 ≤ i := by decide
  rw [← Finset.sum_subset (Finset.subset_univ {0, 1, 2, 3, 4}) fun i _ hi => h i (h1 i hi)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- a pair with the linear terms -/
structure Sy (A B L0 L1 : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R) (q : Fin (2 * 7) → ℤ) : Prop where
  pr : Pr 7 A B
  upL0 : ∀ i j, j < i → L0 i j = 0
  upL1 : ∀ i j, j < i → L1 i j = 0
  r1 : A * L1 + L0 * B = 0
  r2 : B * L0 + L1 * A = 0
  d0 : ∀ i, Even (q i) → IsUnit (L0 i i)
  d0' : ∀ i, Odd (q i) → L0 i i = 0
  d1 : ∀ i, Even (q i) → L1 i i = 0
  d1' : ∀ i, Odd (q i) → IsUnit (L1 i i)
  q0 : Even (q 0)

theorem coCyc_two {B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R} (h0 : ∀ i, B i 0 = 0)
    {x : Fin (2 * 7) → R} (hx : B *ᵥ x = 0) {i : Fin (2 * 7)} (hi : i ≠ 0) (hu : IsUnit (x i)) :
    CoCyc B 2 := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨Matrix.of fun r c => ![(Pi.single 0 1 : Fin (2 * 7) → R) r,
      x r - x 0 * (Pi.single 0 1 : Fin (2 * 7) → R) r] c,
    Matrix.of fun c r => ![(Pi.single 0 1 : Fin (2 * 7) → R) r,
      (↑u⁻¹ : R) * (Pi.single i 1 : Fin (2 * 7) → R) r] c, ?_, ?_⟩
  · ext r c
    have := congrFun hx r
    simp only [mulVec, dotProduct] at this
    fin_cases c
    · simp [Matrix.mul_apply, Pi.single_apply, h0]
    · simp [Matrix.mul_apply, Pi.single_apply, h0, mul_sub, this]
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Pi.single_apply, hi, ← hu, hi.symm]

theorem Pr.a12 {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R) (h : Pr 7 A B) :
    A 1 2 = 0 := by
  have h2 : (B * A) 0 2 = 0 := by rw [h.good.BA]; rfl
  rw [Matrix.mul_apply, sum5 _ fun i hi => by
    rw [h.upA i 2 (le_trans (by decide) hi), mul_zero]] at h2
  rw [h.upB 0 0 le_rfl, h.upA 2 2 le_rfl, h.upA 3 2 (by decide), h.upA 4 2 (by decide)] at h2
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left (h.symm.col1_ne hR hR')

theorem Pr.a2 {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R) (h : Pr 7 A B)
    (i : Fin (2 * 7)) (hi : i ≠ 0) : A i 2 = 0 := by
  by_cases h1 : i = 1
  · rw [h1]; exact h.a12 hR hR'
  · exact h.upA _ _ (by revert i; decide)

theorem Pr.a1 {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R} (h : Pr 7 A B)
    (i : Fin (2 * 7)) (hi : i ≠ 0) : A i 1 = 0 :=
  h.upA _ _ (by revert i; decide)

theorem Pr.a0 {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R} (h : Pr 7 A B)
    (i : Fin (2 * 7)) : A i 0 = 0 :=
  h.upA _ _ (Fin.zero_le _)

/-- if column 3 leaves the first line, the entry `(3,4)` of the partner vanishes -/
theorem Pr.a34 {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R) (h : Pr 7 A B)
    (i : Fin (2 * 7)) (hi : i = 1 ∨ i = 2) (h0 : B i 3 ≠ 0) : A 3 4 = 0 := by
  have h2 : (B * A) i 4 = 0 := by rw [h.good.BA]; rfl
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  rw [Matrix.mul_apply, sum5 _ fun i hi => by
    rw [h.upA i 4 (le_trans (by decide) hi), mul_zero]] at h2
  rw [h.symm.a0, h.symm.a1 i hi0, h.symm.a2 hR hR' i hi0, h.upA 4 4 le_rfl] at h2
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_left h0

namespace Sy
variable {A B L0 L1 : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R} {q : Fin (2 * 7) → ℤ}
  (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R)

theorem l1_0 (h : Sy A B L0 L1 q) (l : Fin (2 * 7)) : L1 l 0 = 0 := by
  by_cases hl : l = 0
  · rw [hl]; exact h.d1 0 h.q0
  · exact h.upL1 _ _ (Fin.pos_of_ne_zero hl)

theorem r2v (h : Sy A B L0 L1 q) (v : Fin (2 * 7) → R) :
    B *ᵥ (L0 *ᵥ v) = - (L1 *ᵥ (A *ᵥ v)) := by
  rw [mulVec_mulVec, mulVec_mulVec, eq_neg_iff_add_eq_zero, ← add_mulVec, h.r2, zero_mulVec]

/-- `L1` kills the first line -/
theorem l1_kill (h : Sy A B L0 L1 q) {w : Fin (2 * 7) → R} (hw : ∀ i, i ≠ 0 → w i = 0) :
    L1 *ᵥ w = 0 := by
  ext l
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = 0
  · rw [hi, h.l1_0, zero_mul]
  · rw [hw i hi, mul_zero]

include hR hR'

theorem odd_of (h : Sy A B L0 L1 q) (m : Fin (2 * 7)) (hm : m ≠ 0)
    (hA : ∀ i, i ≠ 0 → A i m = 0) : Odd (q m) := by
  rw [← Int.not_even_iff_odd]
  intro he
  refine h.pr.symm.not_coCyc hR hR' (coCyc_two h.pr.symm.a0 (x := L0 *ᵥ Pi.single m 1) ?_ hm ?_)
  · rw [h.r2v, h.l1_kill, neg_zero]
    intro i hi
    simpa using hA i hi
  · simpa using h.d0 m he

theorem q1 (h : Sy A B L0 L1 q) : Odd (q 1) := h.odd_of hR hR' 1 (by decide) h.pr.a1
theorem q2 (h : Sy A B L0 L1 q) : Odd (q 2) := h.odd_of hR hR' 2 (by decide) (h.pr.a2 hR hR')

/-- entries 1,2 of `B *ᵥ y` -/
theorem ent (h : Pr 7 A B) {y : Fin (2 * 7) → R} (hy : ∀ i, 5 ≤ i → y i = 0) (i : Fin (2 * 7))
    (hi : i ≠ 0) : (A *ᵥ y) i = A i 3 * y 3 + A i 4 * y 4 := by
  simp only [mulVec, dotProduct]
  rw [sum5 _ fun i hi => by rw [hy i hi, mul_zero], h.a0, h.a1 i hi, h.a2 hR hR' i hi]
  simp

/-- the relation between the parts of columns 3 (0-based) of `A` and `B`. -/
theorem w_zero (h : Sy A B L0 L1 q) {w : Fin (2 * 7) → R} (hw : ∀ i, 3 ≤ i → w i = 0)
    (h1 : (L1 *ᵥ w) 1 = 0) (h2 : (L1 *ᵥ w) 2 = 0) : ∀ i, i ≠ 0 → w i = 0 := by
  have hw5 : ∀ i, 5 ≤ i → w i = 0 := fun i hi => hw i (le_trans (by decide) hi)
  simp only [mulVec, dotProduct] at h1 h2
  rw [sum5 _ fun i hi => by rw [hw5 i hi, mul_zero], hw 3 (by decide), hw 4 (by decide),
    h.l1_0] at h1 h2
  rw [h.upL1 2 1 (by decide)] at h2
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h1 h2
  have h3 : w 2 = 0 := (mul_eq_zero.1 h2).resolve_left (h.d1' 2 (h.q2 hR hR')).ne_zero
  rw [h3, mul_zero, add_zero] at h1
  have h4 : w 1 = 0 := (mul_eq_zero.1 h1).resolve_left (h.d1' 1 (h.q1 hR hR')).ne_zero
  intro i hi
  by_cases hi1 : i = 1
  · rw [hi1, h4]
  by_cases hi2 : i = 2
  · rw [hi2, h3]
  exact hw i (by revert i; decide)

theorem exA (h : Sy A B L0 L1 q) (h3 : Even (q 3)) : ∃ i, (i = 1 ∨ i = 2) ∧ A i 3 ≠ 0 := by
  by_contra h0
  push Not at h0
  refine Int.not_even_iff_odd.2 (h.odd_of hR hR' 3 (by decide) fun i hi => ?_) h3
  by_cases h1 : i = 1 ∨ i = 2
  · exact h0 i h1
  · exact h.pr.upA _ _ (by revert i; decide)

theorem exB (h : Sy A B L0 L1 q) (h3 : Even (q 3)) : ∃ i, (i = 1 ∨ i = 2) ∧ B i 3 ≠ 0 := by
  by_contra h0
  push Not at h0
  obtain ⟨i, hi, hA⟩ := h.exA hR hR' h3
  refine hA ?_
  have hz : ∀ i, 5 ≤ i → (L0 *ᵥ Pi.single 3 1) i = 0 := fun i hi => by
    simpa using h.upL0 i 3 (lt_of_lt_of_le (by decide) hi)
  have key : ∀ i, (i = 1 ∨ i = 2) → (L1 *ᵥ (A *ᵥ Pi.single 3 1)) i = 0 := by
    intro i hi
    have h1 := congrFun (h.r2v (Pi.single 3 1)) i
    rw [ent hR hR' h.pr.symm hz i (by rcases hi with rfl | rfl <;> decide), h0 i hi] at h1
    have h4 : (L0 *ᵥ Pi.single 3 1) 4 = 0 := by simpa using h.upL0 4 3 (by decide)
    rw [h4] at h1
    simpa using h1.symm
  have := h.w_zero hR hR' (w := A *ᵥ Pi.single 3 1)
    (fun i hi => by simpa using h.pr.upA i 3 hi) (key 1 (Or.inl rfl)) (key 2 (Or.inr rfl)) i
    (by rcases hi with rfl | rfl <;> decide)
  simpa using this

theorem free34 (h : Sy A B L0 L1 q) (h3 : Even (q 3)) (h4 : Even (q 4)) :
    Module.Free R (Kf B 5) := by
  have hA34 : A 3 4 = 0 := by
    obtain ⟨i, hi, hB⟩ := h.exB hR hR' h3
    exact h.pr.a34 hR hR' i hi hB
  let g : (Fin (2 * 7) → R) →ₗ[R] (Fin 2 → R) := LinearMap.funLeft R R ![3, 4]
  let f := g.domRestrict (Kf B 5)
  have h5 : ∀ i : Fin (2 * 7), 5 ≤ i → 5 ≤ (i : ℕ) := by decide
  have h5' : ∀ i : Fin (2 * 7), 5 ≤ (i : ℕ) → 5 ≤ i := by decide
  have hsat : Sat (LinearMap.range f) := by
    rintro r z hr ⟨⟨x, hx1, hx2⟩, hx⟩
    have hx3 : x 3 = r * z 0 := congrFun hx 0
    have hx4 : x 4 = r * z 1 := congrFun hx 1
    have hBx : B *ᵥ x = 0 := hx2
    have hz : ∀ i, i ≠ 0 → B i 3 * z 0 + B i 4 * z 1 = 0 := by
      intro i hi
      have h1 := ent hR hR' h.pr.symm (y := x) (fun i hi => hx1 i (h5 i hi)) i hi
      rw [hBx, hx3, hx4] at h1
      have : r * (B i 3 * z 0 + B i 4 * z 1) = 0 := by
        rw [Pi.zero_apply] at h1; rw [h1]; ring
      exact (mul_eq_zero.1 this).resolve_left hr
    obtain ⟨u3, hu3⟩ := h.d0 3 h3
    obtain ⟨u4, hu4⟩ := h.d0 4 h4
    let b : R := ↑u4⁻¹ * z 1
    let a : R := ↑u3⁻¹ * (z 0 - L0 3 4 * b)
    have hb : L0 4 4 * b = z 1 := by simp [b, ← hu4]
    have ha : L0 3 3 * a + L0 3 4 * b = z 0 := by simp [a, ← hu3]
    let v : Fin (2 * 7) → R := Pi.single 3 a + Pi.single 4 b
    have hv : ∀ (M : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R) i, (M *ᵥ v) i = M i 3 * a + M i 4 * b := by
      intro M i
      simp [v, mulVec_add]; ring
    have hy3 : (L0 *ᵥ v) 3 = z 0 := by rw [hv, ha]
    have hy4 : (L0 *ᵥ v) 4 = z 1 := by rw [hv, h.upL0 4 3 (by decide), zero_mul, zero_add, hb]
    have hy5 : ∀ i, 5 ≤ i → (L0 *ᵥ v) i = 0 := fun i hi => by
      rw [hv, h.upL0 i 3 (lt_of_lt_of_le (by decide) hi),
        h.upL0 i 4 (lt_of_lt_of_le (by decide) hi)]; simp
    have hB : ∀ i, i ≠ 0 → (L1 *ᵥ (A *ᵥ v)) i = 0 := by
      intro i hi
      have h1 := congrFun (h.r2v v) i
      rw [ent hR hR' h.pr.symm hy5 i hi, hy3, hy4, hz i hi] at h1
      simpa using h1.symm
    have hw := h.w_zero hR hR' (w := A *ᵥ v) (fun i hi => by
      rw [hv, h.pr.upA i 3 hi]
      by_cases hi3 : i = 3
      · rw [hi3, hA34]; simp
      · rw [h.pr.upA i 4 (by revert i; decide)]; simp) (hB 1 (by decide)) (hB 2 (by decide))
    refine ⟨⟨L0 *ᵥ v, fun i hi => hy5 i (h5' i hi), ?_⟩, ?_⟩
    · change B *ᵥ (L0 *ᵥ v) = 0
      rw [h.r2v, h.l1_kill hw, neg_zero]
    · ext i
      fin_cases i
      · exact hy3
      · exact hy4
  have hker : (LinearMap.ker f).map (Kf B 5).subtype = Kf B 3 := by
    ext x
    constructor
    · rintro ⟨⟨x, hx1, hx2⟩, hx, rfl⟩
      refine ⟨fun i hi => ?_, hx2⟩
      have hx' : f ⟨x, hx1, hx2⟩ = 0 := hx
      by_cases h6 : i = 3
      · rw [h6]; exact congrFun hx' 0
      by_cases h7 : i = 4
      · rw [h7]; exact congrFun hx' 1
      · exact hx1 i (by revert i; decide)
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨x, FF_mono (by omega) hx1, hx2⟩, ?_, rfl⟩
      change f _ = 0
      ext i
      fin_cases i
      · exact hx1 3 (by decide)
      · exact hx1 4 (by decide)
  have r5 := h.pr.symm.rank5 hR hR'
  have r5' := rank_add B (show 5 ≤ 2 * 7 by omega)
  have r3 := rank_add B (show 3 ≤ 2 * 7 by omega)
  have r3a : Module.finrank R (Im B 3) ≤ 1 := by
    have : Im B 3 ≤ FF R (2 * 7) 1 := by
      refine Im_le _ fun i hi l hl => ?_
      have hl0 : l ≠ 0 := by rintro rfl; exact absurd hl (by decide)
      by_cases h6 : i = 0
      · rw [h6]; exact h.pr.symm.a0 l
      by_cases h7 : i = 1
      · rw [h7]; exact h.pr.symm.a1 l hl0
      · have : i = 2 := by clear * - hi h6 h7; revert i; decide
        rw [this]; exact h.pr.symm.a2 hR hR' l hl0
    have := finrank_mono' this
    rwa [finrank_FF (by omega)] at this
  have r3b : 1 ≤ Module.finrank R (Im B 3) := by
    have h9 : B.col 1 ∈ Im B 3 := col_mem_Im B (i := 1) (by decide)
    have h10 : Submodule.span R {B.col 1} ≤ Im B 3 := by simpa using h9
    have := finrank_mono' h10
    rwa [finrank_span_one fun h1 => h.pr.symm.col1_ne hR hR' (congrFun h1 0)] at this
  have hk3 : Module.Free R (Kf B 3) := free_sat hR' (k := 1) (by omega) (sat_Kf B 3)
    (le_inf (FF_mono (by omega)) h.pr.FF_one_le) (by omega)
  have hkf : Module.Free R (LinearMap.ker f) := by
    rw [← hker] at hk3
    exact Module.Free.of_equiv (Submodule.equivSubtypeMap (Kf B 5) _).symm
  have hrk : Module.finrank R (LinearMap.ker f) = Module.finrank R (Kf B 3) := by
    rw [← hker]; exact (Submodule.equivSubtypeMap (Kf B 5) _).finrank_eq
  have hrg := LinearMap.finrank_range_add_finrank_ker f
  have hfr : Module.Free R (LinearMap.range f) := free_sat_one hR' hsat (by omega)
  have hkf' : Module.Free R (LinearMap.ker f.rangeRestrict) := by
    rw [LinearMap.ker_rangeRestrict]; exact hkf
  exact free_of_surj f.rangeRestrict f.surjective_rangeRestrict

theorem extra_aux (h : Sy A B L0 L1 q) (m : Fin (2 * 7)) (hm : ∀ i, 3 ≤ i → B i m = 0) :
    ∀ i, i ≠ 0 → (A * L1) i m = 0 := by
  have h2 : ∀ i, 2 ≤ i → (A * L1) i m = 0 := by
    intro i hi
    have h1 := congrFun (congrFun h.r1 i) m
    have h3 : (L0 * B) i m = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : 3 ≤ s
      · rw [hm s hs, mul_zero]
      · by_cases hs2 : s < i
        · rw [h.upL0 i s hs2, zero_mul]
        · have h4 : s = 2 ∧ i = 2 := by clear * - hi hs hs2; revert i s; decide
          rw [h4.1, h4.2, h.d0' 2 (h.q2 hR hR'), zero_mul]
    rw [Matrix.add_apply, h3, add_zero] at h1
    exact h1
  have h3 : (B * (A * L1)) 0 m = 0 := by rw [← Matrix.mul_assoc, h.pr.good.BA]; simp
  rw [Matrix.mul_apply, sum5 _ fun i hi => by rw [h2 i (le_trans (by decide) hi), mul_zero],
    h2 2 (by decide), h2 3 (by decide), h2 4 (by decide), h.pr.symm.a0] at h3
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (h.pr.symm.col1_ne hR hR')
  intro i hi
  by_cases h1 : i = 1
  · rw [h1, h4]
  · exact h2 i (by revert i; decide)

theorem extra (h : Sy A B L0 L1 q) : ∃ m : Fin (2 * 7), (m = 3 ∨ m = 4) ∧ Odd (q m) ∧
    ∀ i, i ≠ 0 → (A * L1) i m = 0 := by
  rcases Int.even_or_odd (q 3) with h3 | h3
  · have h4 : Odd (q 4) := by
      rw [← Int.not_even_iff_odd]
      exact fun h4 => h.pr.symm.not_free hR hR' (h.free34 hR hR' h3 h4)
    obtain ⟨i, hi, hA⟩ := h.exA hR hR' h3
    refine ⟨4, Or.inr rfl, h4, h.extra_aux hR hR' 4 fun i hi => ?_⟩
    by_cases hi3 : i = 3
    · rw [hi3]; exact h.pr.symm.a34 hR hR' _ ‹_› hA
    · exact h.pr.upB _ _ (by revert i; decide)
  · exact ⟨3, Or.inl rfl, h3, h.extra_aux hR hR' 3 fun i hi => h.pr.upB _ _ hi⟩

end Sy

theorem Pr.minors {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R) (h : Pr 7 A B)
    (i i' j j' : Fin (2 * 7)) (hi : 9 ≤ i) (hi' : 9 ≤ i') (hj : j ≤ 12) (hj' : j' ≤ 12) :
    A i j * A i' j' = A i j' * A i' j := by
  have hr := h.tr.rank5 hR hR'
  have hc := h.corner hR hR'
  have h5 : ∀ i : Fin (2 * 7), 9 ≤ i → ((i.rev : Fin (2 * 7)) : ℕ) < 5 := by decide
  let v : Fin 3 → Im (TR A) 5 := ![⟨_, col_mem_Im (TR A) (h5 i hi)⟩,
    ⟨_, col_mem_Im (TR A) (h5 i' hi')⟩, ⟨_, col_mem_Im (TR A) (h5 12 (by decide))⟩]
  have hv : ¬ LinearIndependent R v := by
    intro hl
    have := hl.fintype_card_le_finrank
    rw [hr] at this
    simp at this
  obtain ⟨g, hg, hg0⟩ := Fintype.not_linearIndependent_iff.1 hv
  have key : ∀ l, g 0 * A i l + g 1 * A i' l + g 2 * A 12 l = 0 := by
    intro l
    have := congrFun (congrArg Subtype.val hg) l.rev
    simpa [Fin.sum_univ_three, v, TR_apply] using this
  have k1 := key j
  have k2 := key j'
  rw [h.upA 12 j hj, mul_zero, add_zero] at k1
  rw [h.upA 12 j' hj', mul_zero, add_zero] at k2
  have e0 : g 0 * (A i j * A i' j' - A i j' * A i' j) = 0 := by
    linear_combination A i' j' * k1 - A i' j * k2
  have e1 : g 1 * (A i j * A i' j' - A i j' * A i' j) = 0 := by
    linear_combination A i j * k2 - A i j' * k1
  rw [← sub_eq_zero]
  by_contra hne
  have g0 := (mul_eq_zero.1 e0).resolve_right hne
  have g1 := (mul_eq_zero.1 e1).resolve_right hne
  have k3 := key 13
  rw [g0, g1, zero_mul, zero_mul, zero_add, zero_add] at k3
  have g2 := (mul_eq_zero.1 k3).resolve_right hc
  obtain ⟨s, hs⟩ := hg0
  fin_cases s
  · exact hs g0
  · exact hs g1
  · exact hs g2

theorem Pr.nonzero {A B : Matrix (Fin (2 * 7)) (Fin (2 * 7)) R}
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) (hR' : ¬ IsField R) (h : Pr 7 A B) :
    ∃ i j : Fin (2 * 7), 9 ≤ i ∧ i ≤ 11 ∧ j ≤ 12 ∧ A i j ≠ 0 := by
  by_contra h0
  push Not at h0
  have hr := h.tr.rank5 hR hR'
  have : Im (TR A) 5 ≤ FF R (2 * 7) 1 := by
    refine Im_le _ fun i hi l hl => ?_
    change A i.rev l.rev = 0
    have hl' : l.rev ≤ 12 := by clear * - hl; revert l; decide
    by_cases hi' : i.rev ≤ 11
    · exact h0 _ _ (by clear * - hi; revert i; decide) hi' hl'
    · exact h.upA _ _ (hl'.trans (by clear * - hi'; revert i; decide))
  have := finrank_mono' this
  rw [finrank_FF (by omega)] at this
  omega

end CarlssonFour
