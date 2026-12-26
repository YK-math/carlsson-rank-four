module

public import CarlssonFour.ReflMod

@[expose] public section

/-! Linear algebra over a factorial domain used in `ShapeMod`. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

section
variable {R : Type u} [CommRing R] [IsDomain R]

/-- vectors supported on the first `j` coordinates -/
def FF (R : Type u) [CommRing R] (N j : ℕ) : Submodule R (Fin N → R) where
  carrier := {x | ∀ i : Fin N, j ≤ (i : ℕ) → x i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c x hx i hi => by simp [hx i hi]

theorem mem_FF {N j : ℕ} {x : Fin N → R} : x ∈ FF R N j ↔ ∀ i : Fin N, j ≤ (i : ℕ) → x i = 0 :=
  Iff.rfl

theorem FF_mono {N j k : ℕ} (h : j ≤ k) : FF R N j ≤ FF R N k :=
  fun _ hx i hi => hx i (h.trans hi)

/-- coordinates of `FF` -/
def FFequiv {N j : ℕ} (h : j ≤ N) : FF R N j ≃ₗ[R] (Fin j → R) where
  toFun x i := x.1 (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
  left_inv x := by
    ext i
    by_cases hi : (i : ℕ) < j
    · simp [hi]
    · simp [hi, x.2 i (not_lt.1 hi)]
  right_inv y := by ext i; simp

theorem finrank_FF {N j : ℕ} (h : j ≤ N) : Module.finrank R (FF R N j) = j := by
  rw [(FFequiv h).finrank_eq]; simp

theorem single_mem_FF {N j : ℕ} {i : Fin N} (h : (i : ℕ) < j) (a : R) :
    Pi.single i a ∈ FF R N j := by
  intro l hl
  have : l ≠ i := by rintro rfl; omega
  simp [this]

theorem FF_le {N j : ℕ} {U : Submodule R (Fin N → R)}
    (h : ∀ i : Fin N, (i : ℕ) < j → Pi.single i 1 ∈ U) : FF R N j ≤ U := by
  intro x hx
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : (i : ℕ) < j
  · refine Submodule.smul_mem _ _ ?_
    convert h i hi using 1
  · simp [hx i (not_lt.1 hi)]

/-- saturated submodules -/
def Sat {V : Type u} [AddCommGroup V] [Module R V] (U : Submodule R V) : Prop :=
  ∀ (r : R) (x : V), r ≠ 0 → r • x ∈ U → x ∈ U

theorem Sat.inf {V : Type u} [AddCommGroup V] [Module R V] {U W : Submodule R V}
    (h : Sat U) (h' : Sat W) : Sat (U ⊓ W) :=
  fun r x hr hx => ⟨h r x hr hx.1, h' r x hr hx.2⟩

theorem sat_FF (N j : ℕ) : Sat (FF R N j) := fun r x hr hx i hi => by
  have := hx i hi
  simpa [hr] using this

theorem sat_ker {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.IsTorsionFree R W] (f : V →ₗ[R] W) : Sat (LinearMap.ker f) := fun r x hr hx => by
  have : r • f x = 0 := by simpa using hx
  exact (smul_eq_zero.1 this).resolve_left hr

/-- saturation -/
def satS {V : Type u} [AddCommGroup V] [Module R V] (W : Submodule R V) : Submodule R V where
  carrier := {x | ∃ r : R, r ≠ 0 ∧ r • x ∈ W}
  add_mem' := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add]
    refine W.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact W.smul_mem _ ha
    · rw [mul_smul]; exact W.smul_mem _ hb
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨r, hr, hx⟩
    exact ⟨r, hr, by rw [smul_comm]; exact W.smul_mem _ hx⟩

theorem le_satS {V : Type u} [AddCommGroup V] [Module R V] (W : Submodule R V) : W ≤ satS W :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem sat_satS {V : Type u} [AddCommGroup V] [Module R V] (W : Submodule R V) : Sat (satS W) := by
  rintro r x hr ⟨s, hs, hx⟩
  exact ⟨s * r, mul_ne_zero hs hr, by rwa [mul_smul]⟩

theorem satS_le {V : Type u} [AddCommGroup V] [Module R V] {W U : Submodule R V} (hU : Sat U)
    (h : W ≤ U) : satS W ≤ U := by
  rintro x ⟨r, hr, hx⟩
  exact hU r x hr (h hx)

theorem finrank_mono' {N : ℕ} [IsNoetherianRing R] {W U : Submodule R (Fin N → R)} (h : W ≤ U) :
    Module.finrank R W ≤ Module.finrank R U :=
  Submodule.finrank_mono h

/-- equal rank implies equal saturation -/
theorem le_satS_of_finrank {N : ℕ} [IsNoetherianRing R] {W U : Submodule R (Fin N → R)}
    (h : W ≤ U) (hr : Module.finrank R U ≤ Module.finrank R W) : U ≤ satS W := by
  intro x hx
  have h1 := Submodule.finrank_quotient_add_finrank (W.comap U.subtype)
  have h2 : Module.finrank R (W.comap U.subtype) = Module.finrank R W :=
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  have h3 : Module.finrank R (U ⧸ W.comap U.subtype) = 0 := by omega
  have h4 := Module.finrank_eq_zero_iff.1 h3 (Submodule.Quotient.mk ⟨x, hx⟩)
  obtain ⟨a, ha, h5⟩ := h4
  refine ⟨a, ha, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h5
  simpa using h5

theorem finrank_satS {N : ℕ} [IsNoetherianRing R] (W : Submodule R (Fin N → R)) :
    Module.finrank R (satS W) ≤ Module.finrank R W := by
  have h1 := Submodule.finrank_quotient_add_finrank (W.comap (satS W).subtype)
  have h2 : Module.finrank R (W.comap (satS W).subtype) = Module.finrank R W :=
    (Submodule.comapSubtypeEquivOfLe (le_satS W)).finrank_eq
  have h3 : Module.finrank R (satS W ⧸ W.comap (satS W).subtype) = 0 := by
    refine Module.finrank_eq_zero_iff.2 fun x => ?_
    obtain ⟨⟨x, r, hr, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨r, hr, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simpa using hx
  omega

theorem free_of_surj {M Q : Type u} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] Q) (hf : Function.Surjective f) [Module.Free R Q]
    [Module.Free R (LinearMap.ker f)] : Module.Free R M := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.2 hf)
  have hg' : ∀ q, f (g q) = q := fun q => LinearMap.congr_fun hg q
  let e : (LinearMap.ker f × Q) ≃ₗ[R] M := LinearEquiv.ofBijective
    ((LinearMap.ker f).subtype.coprod g) (by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨⟨a, ha⟩, q⟩ h
        have h' : a + g q = 0 := by simpa using h
        have hq : q = 0 := by
          have := congrArg f h'
          rw [LinearMap.mem_ker] at ha
          simpa [ha, hg'] using this
        subst hq
        have : a = 0 := by simpa using h'
        subst this; rfl
      · intro m
        refine ⟨(⟨m - g (f m), by simp [hg']⟩, f m), by simp⟩)
  exact Module.Free.of_equiv e

/-- `A` applied to the first `j` coordinates -/
def Im {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (j : ℕ) : Submodule R (Fin N → R) :=
  (FF R N j).map A.mulVecLin

/-- kernel of `A` in the first `j` coordinates -/
def Kf {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (j : ℕ) : Submodule R (Fin N → R) :=
  FF R N j ⊓ LinearMap.ker A.mulVecLin

theorem finrank_dom {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [Module.Finite R V] [IsNoetherianRing R]
    (f : V →ₗ[R] W) (F : Submodule R V) :
    Module.finrank R (F ⊓ LinearMap.ker f : Submodule R V) + Module.finrank R (F.map f)
      = Module.finrank R F := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict F)
  have h1 : LinearMap.range (f.domRestrict F) = F.map f := by
    ext y; simp
  have h2 : (LinearMap.ker (f.domRestrict F)).map F.subtype = F ⊓ LinearMap.ker f := by
    ext y; simp [and_comm]
  rw [h1] at h
  rw [← h2, (Submodule.equivSubtypeMap F _).symm.finrank_eq]
  omega

theorem rank_add {N : ℕ} [IsNoetherianRing R] (A : Matrix (Fin N) (Fin N) R) {j : ℕ} (h : j ≤ N) :
    Module.finrank R (Kf A j) + Module.finrank R (Im A j) = j := by
  rw [Kf, Im, finrank_dom, finrank_FF h]

theorem mulVec_single' {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    A.mulVecLin (Pi.single i 1) = A.col i := by
  simp

theorem Im_le {N : ℕ} (A : Matrix (Fin N) (Fin N) R) {j : ℕ} {U : Submodule R (Fin N → R)}
    (h : ∀ i : Fin N, (i : ℕ) < j → A.col i ∈ U) : Im A j ≤ U := by
  rw [Im, Submodule.map_le_iff_le_comap]
  refine FF_le fun i hi => ?_
  rw [Submodule.mem_comap, mulVec_single']
  exact h i hi

theorem col_mem_Im {N : ℕ} (A : Matrix (Fin N) (Fin N) R) {j : ℕ} {i : Fin N} (h : (i : ℕ) < j) :
    A.col i ∈ Im A j := by
  rw [← mulVec_single']
  exact Submodule.mem_map_of_mem (single_mem_FF h 1)

theorem sat_Kf {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (j : ℕ) : Sat (Kf A j) :=
  (sat_FF N j).inf (sat_ker _)

variable [IsNoetherianRing R] [UniqueFactorizationMonoid R]

theorem Sat.refl (hR : ¬ IsField R) {N : ℕ} {U : Submodule R (Fin N → R)} (hU : Sat U) :
    Refl R U := by
  intro n g w hg hw
  obtain ⟨x, hx⟩ := refl_pi hR (Fin N) n g (fun i => (w i : Fin N → R)) hg
    (fun i j => by simpa using congrArg Subtype.val (hw i j))
  have : ∃ i, g i ≠ 0 := by
    by_contra h
    push Not at h
    exact not_isUnit_zero (hg 0 fun i => by simp [h i])
  obtain ⟨i, hi⟩ := this
  refine ⟨⟨x, hU _ x hi (by rw [← hx i]; exact (w i).2)⟩, fun i => Subtype.ext (hx i)⟩

theorem free_sat_one (hR : ¬ IsField R) {N : ℕ} {U : Submodule R (Fin N → R)} (hU : Sat U)
    (h : Module.finrank R U ≤ 1) : Module.Free R U :=
  (hU.refl hR).free_of_rank_le_one hR h

theorem free_sat (hR : ¬ IsField R) {N k : ℕ} (hk : k ≤ N) {U : Submodule R (Fin N → R)}
    (hU : Sat U) (hF : FF R N k ≤ U) (h : Module.finrank R U ≤ k + 1) : Module.Free R U := by
  let f : (Fin N → R) →ₗ[R] (Fin k → R) := LinearMap.funLeft R R (Fin.castLE hk)
  have hf : Function.Surjective (f.domRestrict U) := by
    intro y
    refine ⟨⟨((FFequiv hk).symm y).1, hF ((FFequiv hk).symm y).2⟩, ?_⟩
    exact (FFequiv hk).apply_symm_apply y
  have h2 : (LinearMap.ker (f.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker f := by
    ext y; simp [and_comm]
  have h1 : U.map f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, hx⟩ := hf y
    exact ⟨x.1, x.2, hx⟩
  have h3 := finrank_dom f U
  rw [h1, finrank_top] at h3
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  have h4 : Module.Free R (U ⊓ LinearMap.ker f : Submodule R (Fin N → R)) :=
    free_sat_one hR (hU.inf (sat_ker f)) (by omega)
  have h5 : Module.Free R (LinearMap.ker (f.domRestrict U)) := by
    rw [← h2] at h4
    exact Module.Free.of_equiv (Submodule.equivSubtypeMap U _).symm
  exact free_of_surj _ hf

end

end CarlssonFour
