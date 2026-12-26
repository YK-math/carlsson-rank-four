module

public import CarlssonFour.CountAux
public import CarlssonFour.Homol

@[expose] public section

/-! `Ext` of the kernels in a good pair. -/

open Matrix

namespace CarlssonFour

universe u

section gen
variable {R : Type u} [CommRing R] {I : Ideal R}

theorem Dep.mono {k l : ℕ} (hkl : l ≤ k) {M : Type u} [AddCommGroup M] [Module R M]
    (h : Dep I k M) : Dep I l M := fun L _ _ _ hL i hi => h L hL i (by omega)

theorem RingHyp.lE_tors (hR : RingHyp R I) (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Finite R L] (hL : Tors I L) {i : ℕ} (hi : i < 4) : lE R i L = 0 :=
  Module.length_eq_zero_iff.2 (hR.dep L hL i hi)

theorem RingHyp.ne_bot [Nontrivial R] (hR : RingHyp R I) : I ≠ ⊥ := by
  rintro rfl
  have h : Tors (⊥ : Ideal R) R := ⟨1, fun r hr x => by
    rw [pow_one] at hr; rw [(Submodule.mem_bot R).1 hr, zero_smul]⟩
  have := Module.length_eq_zero_iff.1 (hR.lE_tors R h (i := 0) (by norm_num))
  have h2 : (LinearMap.id : Module.Dual R R) = 0 := (dual0 (R := R) R).symm.injective
    (Subsingleton.elim _ _)
  exact one_ne_zero (α := R) (by simpa using LinearMap.congr_fun h2 1)

theorem exists_ne [IsDomain R] (hI : I ≠ ⊥) (N : ℕ) : ∃ r ∈ I ^ N, r ≠ 0 := by
  obtain ⟨r, hr, h0⟩ := (Submodule.ne_bot_iff I).1 hI
  exact ⟨r ^ N, Ideal.pow_mem_pow hr N, pow_ne_zero _ h0⟩

theorem Tors.of_surj {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (h : Tors I X) (f : X →ₗ[R] Y) (hf : Function.Surjective f) : Tors I Y := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun r hr y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  rw [← map_smul, h r hr, map_zero]

theorem Tors.of_inj {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (h : Tors I Y) (f : X →ₗ[R] Y) (hf : Function.Injective f) : Tors I X := by
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun r hr x => hf (by rw [map_smul, h r hr, map_zero])⟩

variable [IsNoetherianRing R]
variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]

/-- a map vanishing on `ker f` extends over the target if `coker f` is torsion -/
theorem Dep.ext_range [Module.Finite R Y] (hT : Dep I 2 T) (f : X →ₗ[R] Y)
    (hf : Tors I (Y ⧸ LinearMap.range f)) (χ : X →ₗ[R] T)
    (h : LinearMap.ker f ≤ LinearMap.ker χ) : ∃ ψ : Y →ₗ[R] T, ψ ∘ₗ f = χ := by
  let g : LinearMap.range f →ₗ[R] T :=
    (LinearMap.ker f).liftQ χ h ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := hT.extend_two (LinearMap.range f).subtype (Submodule.subtype_injective _)
    (by rw [Submodule.range_subtype]; exact hf) g
  refine ⟨ψ, LinearMap.ext fun x => ?_⟩
  have h1 := LinearMap.congr_fun hψ ⟨f x, LinearMap.mem_range_self f x⟩
  have h2 : f.quotKerEquivRange.symm ⟨f x, LinearMap.mem_range_self f x⟩ =
      (LinearMap.ker f).mkQ x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h2] at h1
  exact h1

omit [IsNoetherianRing R] in
theorem ext_unique [IsDomain R] (hI : I ≠ ⊥) [Module.IsTorsionFree R T] (f : X →ₗ[R] Y)
    (hf : Tors I (Y ⧸ LinearMap.range f)) (ψ : Y →ₗ[R] T) (h : ψ ∘ₗ f = 0) : ψ = 0 := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨r, hr, h0⟩ := exists_ne hI N
  ext y
  have h1 := hN r hr ((LinearMap.range f).mkQ y)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  obtain ⟨x, hx⟩ := h1
  have h2 : r • ψ y = 0 := by rw [← map_smul, ← hx]; exact LinearMap.congr_fun h x
  exact (smul_eq_zero.1 h2).resolve_left h0

theorem length_ne_top_of_tors [IsLocalRing R] (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Finite R L] (hL : Tors (IsLocalRing.maximalIdeal R) L) : Module.length R L ≠ ⊤ := by
  obtain ⟨N, hN⟩ := hL
  have hN : ∀ r ∈ (IsLocalRing.maximalIdeal R) ^ (N + 1), ∀ x : L, r • x = 0 := fun r hr =>
    hN r (Ideal.pow_le_pow_right (Nat.le_succ N) hr)
  set J := (IsLocalRing.maximalIdeal R) ^ (N + 1) with hJ
  have hJ1 : J ≤ IsLocalRing.maximalIdeal R := Ideal.pow_le_self (Nat.succ_ne_zero N)
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ1))
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hA : IsArtinianRing (R ⧸ J) := by
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal]
    refine ⟨N + 1, ?_⟩
    have : IsLocalRing.maximalIdeal (R ⧸ J) ≤ (IsLocalRing.maximalIdeal R).map
        (Ideal.Quotient.mk J) := by
      intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.mem_map_of_mem _ ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun h => hx (h.map _)
    refine le_bot_iff.1 ((Ideal.pow_right_mono this _).trans ?_)
    rw [← Ideal.map_pow, ← hJ, Ideal.map_quotient_self]
  let _ : Module (R ⧸ J) L := Module.IsTorsionBySet.module (fun x r => hN r.1 r.2 x)
  have : IsScalarTower R (R ⧸ J) L := Module.IsTorsionBySet.isScalarTower _
  have : Module.Finite (R ⧸ J) L := Module.Finite.of_restrictScalars_finite R _ _
  rw [Module.length_eq_of_surjective (R := R ⧸ J) (S := R) (M := L) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

end gen

section good
variable {R : Type u} [CommRing R] {I : Ideal R} {n : ℕ}
  {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R}

theorem Good.swap (h : Good R I n A B) : Good R I n B A where
  AB := h.BA
  BA := h.AB
  memA := h.memB
  memB := h.memA
  tors := by obtain ⟨N, hN⟩ := h.tors; exact ⟨N, fun r hr => ⟨(hN r hr).2, (hN r hr).1⟩⟩
  rkA := h.rkB
  rkB := h.rkA
  rkAt := h.rkBt
  rkBt := h.rkAt
  len := h.len.symm
  lenT := h.lenT.symm

theorem Good.transpose (h : Good R I n A B) : Good R I n Aᵀ Bᵀ where
  AB := by rw [← transpose_mul, h.BA, transpose_zero]
  BA := by rw [← transpose_mul, h.AB, transpose_zero]
  memA := fun i j => h.memA j i
  memB := fun i j => h.memB j i
  tors := by
    obtain ⟨N, hN⟩ := h.tors
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨⟨G, G', h1⟩, ⟨H, H', h2⟩⟩ := hN r hr
    refine ⟨⟨H'ᵀ, Hᵀ, ?_⟩, ⟨G'ᵀ, Gᵀ, ?_⟩⟩
    · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h2, transpose_smul,
        transpose_one]
    · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h1, transpose_smul,
        transpose_one]
  rkA := h.rkAt
  rkB := h.rkBt
  rkAt := h.rkA
  rkBt := h.rkB
  len := h.lenT
  lenT := h.len

theorem Good.range_le (h : Good R I n A B) :
    LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  simp [h.AB]

/-- `B` as a map onto a cofinite part of `ker A` -/
noncomputable def Good.cor (h : Good R I n A B) :
    (Fin (2 * n) → R) →ₗ[R] LinearMap.ker A.mulVecLin :=
  B.mulVecLin.codRestrict _ fun x => h.range_le (LinearMap.mem_range_self _ x)

theorem Good.tors_cor (h : Good R I n A B) :
    Tors I (LinearMap.ker A.mulVecLin ⧸ LinearMap.range h.cor) := by
  obtain ⟨N, hN⟩ := h.tors
  refine ⟨N, fun r hr y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨⟨G, G', h1⟩, -⟩ := hN r hr
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨G *ᵥ x.1, Subtype.ext ?_⟩
  have h2 := congrArg (fun M => M *ᵥ x.1) h1
  have h3 : A *ᵥ x.1 = 0 := x.2
  simp only [add_mulVec, ← mulVec_mulVec, h3, mulVec_zero, add_zero, smul_mulVec, one_mulVec] at h2
  exact h2

theorem Good.range_cor (h : Good R I n A B) : LinearMap.range h.cor =
    (LinearMap.range B.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype := by
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
  exact exists_congr fun y => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem Good.tors_Hgy (h : Good R I n A B) : Tors I (Hgy A B) := by
  have := h.tors_cor
  rwa [h.range_cor] at this

theorem Good.ses_ker (h : Good R I n A B) : SES
    (Submodule.inclusion h.range_le)
    ((LinearMap.range B.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype).mkQ :=
  ⟨Submodule.inclusion_injective _, Submodule.mkQ_surjective _, by
    rw [Submodule.ker_mkQ, Submodule.range_inclusion]⟩

theorem ses_mat (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    SES (LinearMap.ker A.mulVecLin).subtype A.mulVecLin.rangeRestrict :=
  ⟨Submodule.subtype_injective _, LinearMap.surjective_rangeRestrict _, by
    rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]⟩

theorem ses_coker (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    SES (LinearMap.range A.mulVecLin).subtype (LinearMap.range A.mulVecLin).mkQ :=
  ⟨Submodule.subtype_injective _, Submodule.mkQ_surjective _, by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩

variable [IsDomain R] [IsNoetherianRing R]

/-- `(ker B)^* ≅ ker Bᵀ` -/
theorem Good.dual_ker (h : Good R I n A B) (hR : RingHyp R I) :
    ∃ Φ : Module.Dual R (LinearMap.ker B.mulVecLin) ≃ₗ[R] LinearMap.ker Bᵀ.mulVecLin,
      ∀ ψ x, (Φ ψ).1 ⬝ᵥ x = ψ (h.swap.cor x) := by
  let F : Module.Dual R (LinearMap.ker B.mulVecLin) →ₗ[R] (Fin (2 * n) → R) :=
    { toFun := fun ψ i => ψ (h.swap.cor (Pi.single i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : ∀ ψ x, F ψ ⬝ᵥ x = ψ (h.swap.cor x) := by
    intro ψ x
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin (2 * n) → R) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
  have hm : ∀ ψ, F ψ ∈ LinearMap.ker Bᵀ.mulVecLin := by
    intro ψ
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    refine dotProduct_eq_zero _ fun x => ?_
    rw [← dotProduct_mulVec, hF]
    have : h.swap.cor (B *ᵥ x) = 0 := Subtype.ext (by
      show A *ᵥ (B *ᵥ x) = 0
      rw [mulVec_mulVec, h.AB, zero_mulVec])
    rw [this, map_zero]
  refine ⟨LinearEquiv.ofBijective (F.codRestrict _ hm) ⟨?_, ?_⟩, hF⟩
  · rw [injective_iff_map_eq_zero]
    intro ψ hψ
    refine ext_unique hR.ne_bot h.swap.cor h.swap.tors_cor ψ (LinearMap.ext fun x => ?_)
    rw [LinearMap.comp_apply, ← hF, show F ψ = 0 from congrArg Subtype.val hψ, zero_dotProduct]
    rfl
  · rintro ⟨c, hc⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose] at hc
    let χ : (Fin (2 * n) → R) →ₗ[R] R := dotProductBilin R R c
    have hχ : ∀ x, χ x = c ⬝ᵥ x := fun _ => rfl
    have h1 : LinearMap.ker h.swap.cor ≤ LinearMap.ker χ := by
      intro x hx
      have hx : x ∈ LinearMap.ker A.mulVecLin := congrArg Subtype.val hx
      have := ext_unique hR.ne_bot h.cor h.tors_cor
        (χ ∘ₗ (LinearMap.ker A.mulVecLin).subtype) (LinearMap.ext fun y => by
          show c ⬝ᵥ (B *ᵥ y) = 0
          rw [dotProduct_mulVec, hc, zero_dotProduct])
      exact LinearMap.congr_fun this ⟨x, hx⟩
    obtain ⟨ψ, hψ⟩ := (hR.dep.mono (l := 2) (by norm_num)).ext_range h.swap.cor h.swap.tors_cor χ h1
    refine ⟨ψ, Subtype.ext (dotProduct_eq _ _ fun x => ?_)⟩
    exact (hF ψ x).trans (LinearMap.congr_fun hψ x)

theorem Good.len_ext_range (h : Good R I n A B) (hR : RingHyp R I) :
    lE R 1 (LinearMap.range B.mulVecLin) = Module.length R (Hgy Bᵀ Aᵀ) := by
  obtain ⟨Φ, hΦ⟩ := h.dual_ker hR
  rw [(ses_mat B).len_one]
  refine (Submodule.Quotient.equiv _ _ Φ ?_).length_eq
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨_, ⟨χ, rfl⟩, rfl⟩
    refine ⟨fun i => χ (Pi.single i 1), dotProduct_eq _ _ fun x => ?_⟩
    have h2 : ∀ y, (fun i => χ (Pi.single i 1)) ⬝ᵥ y = χ y := by
      intro y
      conv_rhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (y i) : Fin (2 * n) → R) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, h2]
    exact (hΦ ((LinearMap.ker B.mulVecLin).subtype.dualMap χ) x).symm
  · rintro ⟨d, hd⟩
    refine ⟨_, ⟨dotProductBilin R R d, rfl⟩, Subtype.ext (dotProduct_eq _ _ fun x => ?_)⟩
    refine (hΦ _ x).trans ?_
    rw [← hd, mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec]
    rfl

theorem Good.len_ext_ker (h : Good R I n A B) (hR : RingHyp R I) :
    lE R 1 (LinearMap.ker A.mulVecLin) = Module.length R (Hgy Bᵀ Aᵀ) := by
  rw [← h.len_ext_range hR]
  exact h.ses_ker.len_YX 1 (hR.lE_tors _ h.tors_Hgy (by norm_num))
    (hR.lE_tors _ h.tors_Hgy (by norm_num))

omit [IsDomain R] in
theorem Good.len_ext_ker_le (h : Good R I n A B) (hR : RingHyp R I) :
    lE R 1 (LinearMap.ker A.mulVecLin) ≤ Module.length R (Hgy A B) := by
  have hF : ∀ i, 1 ≤ i → lE R i (Fin (2 * n) → R) = 0 := fun i hi => E_zero_of_free _ hi
  have e1 : lE R 1 (LinearMap.ker A.mulVecLin) = lE R 2 (LinearMap.range A.mulVecLin) :=
    (ses_mat A).len_XT 1 (hF _ (by norm_num)) (hF _ (by norm_num))
  have e2 : lE R 2 (LinearMap.ker B.mulVecLin) = lE R 2 (LinearMap.range A.mulVecLin) :=
    h.swap.ses_ker.len_YX 2 (hR.lE_tors _ h.swap.tors_Hgy (by norm_num))
      (hR.lE_tors _ h.swap.tors_Hgy (by norm_num))
  have e3 : lE R 2 (LinearMap.ker B.mulVecLin) = lE R 3 (LinearMap.range B.mulVecLin) :=
    (ses_mat B).len_XT 2 (hF _ (by norm_num)) (hF _ (by norm_num))
  have e4 : lE R 3 (LinearMap.ker A.mulVecLin) = 0 := by
    rw [(ses_mat A).len_XT 3 (hF _ (by norm_num)) (hF _ (by norm_num)),
      (ses_coker A).len_XT 4 (hF _ (by norm_num)) (hF _ (by norm_num))]
    exact Module.length_eq_zero_iff.2 (hR.gd _)
  rw [e1, ← e2, e3]
  exact (h.ses_ker.len_XT_le 3 e4).trans (hR.top _ h.tors_Hgy)

/-- the dual of `ker A` has at most as much `Ext^1` as `ker A` -/
theorem Good.len_dual_le (h : Good R I n A B) (hR : RingHyp R I) :
    lE R 1 (Module.Dual R (LinearMap.ker A.mulVecLin)) ≤ lE R 1 (LinearMap.ker A.mulVecLin) := by
  obtain ⟨Φ, -⟩ := h.swap.dual_ker hR
  rw [lE_congr Φ 1 le_rfl, h.len_ext_ker hR, ← h.lenT]
  exact h.transpose.len_ext_ker_le hR

end good

theorem Good.len_ext_ker_ne_top {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R}
    (h : Good R (IsLocalRing.maximalIdeal R) n A B)
    (hR : RingHyp R (IsLocalRing.maximalIdeal R)) :
    lE R 1 (LinearMap.ker A.mulVecLin) ≠ ⊤ := by
  rw [h.len_ext_ker hR]
  exact length_ne_top_of_tors _ h.swap.transpose.tors_Hgy

end CarlssonFour
