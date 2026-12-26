module

public import CarlssonFour.Homol

@[expose] public section

/-! The localization of the polynomial ring at the origin. -/

open Matrix CategoryTheory Abelian RingTheory.Sequence

namespace CarlssonFour

universe u

section general
variable {R : Type u} [CommRing R]

/-- vanishing of `Ext^i(N, R)` for `i ≥ 5` -/
def Van (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ i, 5 ≤ i → Subsingleton (Ext (ModuleCat.of R N) (ModuleCat.of R R) i)

variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]

theorem Van.of_subsingleton [Subsingleton T] : Van (R := R) T := by
  intro i _
  have hz : Limits.IsZero (ModuleCat.of R T) := ModuleCat.isZero_of_subsingleton _
  refine ⟨fun a b => ?_⟩
  rw [← Ext.mk₀_id_comp a, ← Ext.mk₀_id_comp b, hz.eq_of_src (𝟙 (ModuleCat.of R T)) 0]
  simp

theorem Van.mid (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hX : Van (R := R) X) (hT : Van (R := R) T) : Van (R := R) Y := by
  intro i hi
  have h1 := hX i hi
  have h3 := hT i hi
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ (scx_exact f g hf hg hfg)
    (ModuleCat.of R R) x (h1.elim _ _)
  rw [h3.elim y 0, Ext.comp_zero]

theorem Van.equiv (e : X ≃ₗ[R] Y) (hX : Van (R := R) X) : Van (R := R) Y :=
  Van.mid (T := PUnit.{u+1}) e.toLinearMap 0 e.injective (fun x => ⟨0, Subsingleton.elim _ _⟩)
    (by rw [LinearMap.ker_zero]; exact e.range) hX Van.of_subsingleton

theorem van_quot [IsNoetherianRing R] [IsLocalRing R]
    (h0 : Van (R := R) (R ⧸ IsLocalRing.maximalIdeal R)) (p : Ideal R) :
    p.IsPrime → Van (R := R) (R ⧸ p) := by
  induction p using WellFoundedGT.induction with
  | ind p ih =>
  intro hp
  by_cases hpm : p = IsLocalRing.maximalIdeal R
  · rw [hpm]; exact h0
  obtain ⟨x, hxm, hxp⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hpm)
  have key : ∀ (N : Type u) [AddCommGroup N] [Module R N] (_ : Module.Finite R N),
      p ⊔ Ideal.span {x} ≤ Module.annihilator R N → Van (R := R) N := by
    intro N _ _ hN
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R hN
      (motive := fun N _ _ _ => p ⊔ Ideal.span {x} ≤ Module.annihilator R N → Van (R := R) N)
      ?_ ?_ ?_
    · intro N _ _ _ _ _
      exact Van.of_subsingleton
    · intro N _ _ _ q e h
      rw [e.annihilator_eq, Ideal.annihilator_quotient, sup_le_iff,
        Ideal.span_singleton_le_iff_mem] at h
      refine Van.equiv e.symm (ih q.asIdeal (lt_of_le_of_ne h.1 ?_) q.2)
      intro h'
      exact hxp (h'.symm ▸ h.2)
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h1 h3 h
      exact Van.mid f g hf hg (LinearMap.exact_iff.1 hfg).symm
        (h1 (h.trans (LinearMap.annihilator_le_of_injective f hf)))
        (h3 (h.trans (LinearMap.annihilator_le_of_surjective g hg)))
  let f : (R ⧸ p) →ₗ[R] (R ⧸ p) := x • LinearMap.id
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    intro h
    have h' : Ideal.Quotient.mk p (x * r) = 0 := h
    rw [Ideal.Quotient.eq_zero_iff_mem] at h' ⊢
    exact (hp.mem_or_mem h').resolve_left hxp
  have hN := key ((R ⧸ p) ⧸ LinearMap.range f) inferInstance (by
    refine sup_le ?_ ?_
    · refine le_trans (le_of_eq Ideal.annihilator_quotient.symm)
        (LinearMap.annihilator_le_of_surjective (LinearMap.range f).mkQ
          (Submodule.mkQ_surjective _))
    · rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
      intro m
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨m, rfl⟩)
  have se := scx_exact f (LinearMap.range f).mkQ hf (Submodule.mkQ_surjective _) (by simp)
  intro i hi
  have h2 := hN (i + 1) (by omega)
  have hb : (⊤ : Submodule R (Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R R) i)) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) _
      Module.Finite.fg_top ?_ (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    intro y _
    obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₁ se (ModuleCat.of R R) y
      (n₁ := i + 1) (by omega) (h2.elim _ _)
    have : (Ext.mk₀ (scx f (LinearMap.range f).mkQ (by simp)).f).comp z (zero_add i) = x • z := by
      have h : (scx f (LinearMap.range f).mkQ (by simp)).f =
        x • 𝟙 (ModuleCat.of R (R ⧸ p)) := rfl
      rw [h, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
    rw [this]
    exact Submodule.smul_mem_smul hxm trivial
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top hb.symm)

theorem van_all [IsNoetherianRing R] [IsLocalRing R]
    (h0 : Van (R := R) (R ⧸ IsLocalRing.maximalIdeal R)) (N : Type u) [AddCommGroup N]
    [Module R N] [hN : Module.Finite R N] : Van (R := R) N := by
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R hN
    (motive := fun N _ _ _ => Van (R := R) N) ?_ ?_ ?_
  · intro N _ _ _ _
    exact Van.of_subsingleton
  · intro N _ _ _ q e
    exact Van.equiv e.symm (van_quot h0 q.asIdeal q.2)
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h1 h3
    exact Van.mid f g hf hg (LinearMap.exact_iff.1 hfg).symm h1 h3

theorem van_res [IsNoetherianRing R] [IsLocalRing R] (rs : List R) (reg : IsRegular R rs)
    (hrs : Ideal.ofList rs = IsLocalRing.maximalIdeal R) (hl : rs.length = 4) :
    Van (R := R) (R ⧸ IsLocalRing.maximalIdeal R) := by
  have h := ModuleCat.projectiveDimension_quotient_eq_length.{u} rs reg
  have e : (Shrink.{u} (R ⧸ Ideal.ofList rs)) ≃ₗ[R] (R ⧸ Ideal.ofList rs) := Shrink.linearEquiv R _
  rw [hl] at h
  have h5 : HasProjectiveDimensionLT (ModuleCat.of R (Shrink.{u} (R ⧸ Ideal.ofList rs))) 5 := by
    rw [← projectiveDimension_lt_iff, h]
    norm_cast
  rw [← hrs]
  refine Van.equiv e fun i hi => ?_
  exact HasProjectiveDimensionLT.subsingleton _ 5 i hi _

theorem length_le_add {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (a : A →ₗ[R] B) (b : B →ₗ[R] C)
    (h : LinearMap.ker b ≤ LinearMap.range a) :
    Module.length R B ≤ Module.length R A + Module.length R C := by
  rw [Module.length_eq_add_of_exact (LinearMap.ker b).subtype b.rangeRestrict
    (Submodule.subtype_injective _) b.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff]; simp)]
  refine add_le_add ?_ (Module.length_le_of_injective (LinearMap.range b).subtype
    (Submodule.subtype_injective _))
  exact (Module.length_le_of_injective (Submodule.inclusion h)
    (Submodule.inclusion_injective h)).trans
    (Module.length_le_of_surjective a.rangeRestrict a.surjective_rangeRestrict)

theorem ext_shift (I : Ideal R) (rs : List R) : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    IsWeaklyRegular M rs → (∀ r ∈ rs, r ∈ I) →
    Module.length R (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) rs.length) ≤
      Module.length R ((R ⧸ I) →ₗ[R] (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M))) := by
  induction rs with
  | nil =>
    intro M _ _ _ _
    have e1 : (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by simp)
    have e : Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R M) 0 ≃ₗ[R]
        ((R ⧸ I) →ₗ[R] (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M))) :=
      (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).trans (LinearEquiv.congrRight e1.symm)
    exact e.length_eq.le
  | cons x rs ih =>
    intro M _ _ reg mem
    rw [isWeaklyRegular_cons_iff] at reg
    have se := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) reg.1
    have h1 := ih (QuotSMulTop x M) reg.2 (fun r hr => mem r (List.mem_cons_of_mem _ hr))
    have e1 := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs
    rw [(LinearEquiv.congrRight (M := R ⧸ I) e1).length_eq]
    refine le_trans ?_ h1
    refine Module.length_le_of_surjective
      ((Ext.bilinearCompOfLinear R (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (QuotSMulTop x M))
        (ModuleCat.of R M) rs.length 1 (rs.length + 1) rfl).flip se.extClass) ?_
    intro y
    refine Ext.covariant_sequence_exact₁ _ se y ?_ rfl
    have hx : x • 𝟙 (ModuleCat.of R (R ⧸ I)) = 0 := by
      refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
      change Ideal.Quotient.mk I (x * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right _ (mem x (by simp))
    refine (Ext.smul_eq_comp_mk₀ y x).symm.trans ?_
    calc x • y = x • ((Ext.mk₀ (𝟙 _)).comp y (zero_add _)) := by rw [Ext.mk₀_id_comp]
      _ = 0 := by rw [← Ext.smul_comp, ← Ext.mk₀_smul, hx, Ext.mk₀_zero, Ext.zero_comp]

theorem ringHyp_of_regular [IsNoetherianRing R] [IsLocalRing R] (rs : List R)
    (reg : IsRegular R rs) (hrs : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (hl : rs.length = 4) : RingHyp R (IsLocalRing.maximalIdeal R) where
  dep := hl ▸ dep_of_regular (IsLocalRing.maximalIdeal.isMaximal R).ne_top rs
    (fun r hr => by rw [← hrs]; exact Ideal.subset_span hr) reg
  gd := fun X _ _ _ => van_all (van_res rs reg hrs hl) X 5 le_rfl
  top := by
    have hk : Module.length R (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
        (ModuleCat.of R R) 4) ≤ 1 := by
      have h := ext_shift (IsLocalRing.maximalIdeal R) rs R reg.toIsWeaklyRegular
        (fun r hr => by rw [← hrs]; exact Ideal.subset_span hr)
      rw [hl, hrs] at h
      refine h.trans ?_
      have e : (R ⧸ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R R)) ≃ₗ[R]
        (R ⧸ IsLocalRing.maximalIdeal R) := Submodule.quotEquivOfEq _ _ (by simp)
      have hs : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
        isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal R).out
      rw [← Module.length_eq_one_iff.2 hs, ← e.length_eq]
      refine Module.length_le_of_injective (LinearMap.applyₗ (1 : R ⧸ IsLocalRing.maximalIdeal R)) ?_
      intro a b hab
      ext
      exact hab
    intro L _ _ hL
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R hL
      (motive := fun L _ _ _ => Tors (IsLocalRing.maximalIdeal R) L →
        Module.length R (Ext (ModuleCat.of R L) (ModuleCat.of R R) 4) ≤ Module.length R L)
      ?_ ?_ ?_
    · intro N _ _ _ _ _
      have hz : Limits.IsZero (ModuleCat.of R N) := ModuleCat.isZero_of_subsingleton _
      have : Subsingleton (Ext (ModuleCat.of R N) (ModuleCat.of R R) 4) := by
        refine ⟨fun a b => ?_⟩
        rw [← Ext.mk₀_id_comp a, ← Ext.mk₀_id_comp b, hz.eq_of_src (𝟙 (ModuleCat.of R N)) 0]
        simp
      rw [Module.length_eq_zero]
      exact zero_le
    · intro N _ _ _ q e hN
      have hq : q.asIdeal = IsLocalRing.maximalIdeal R := by
        obtain ⟨n, hn⟩ := hN
        refine le_antisymm (IsLocalRing.le_maximalIdeal q.2.ne_top) (q.2.le_of_pow_le (n := n) ?_)
        intro r hr
        have h1 := hn r hr (e.symm 1)
        rw [← map_smul, LinearEquiv.map_eq_zero_iff] at h1
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1]
        exact (mul_one _).symm
      have hs : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
        isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal R).out
      have e' : N ≃ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R) := hq ▸ e
      rw [e'.length_eq, Module.length_eq_one_iff.2 hs]
      refine le_trans ?_ hk
      refine Module.length_le_of_injective (Ext.bilinearCompOfLinear R _ _ (ModuleCat.of R R)
        0 4 4 rfl (Ext.mk₀ (ModuleCat.ofHom e'.symm.toLinearMap))) ?_
      intro a b hab
      have hab' : (Ext.mk₀ (ModuleCat.ofHom e'.symm.toLinearMap)).comp a (zero_add 4) =
        (Ext.mk₀ (ModuleCat.ofHom e'.symm.toLinearMap)).comp b (zero_add 4) := hab
      have h2 := congrArg
        (fun t => (Ext.mk₀ (ModuleCat.ofHom e'.toLinearMap)).comp t (zero_add 4)) hab'
      have h3 : ModuleCat.ofHom e'.toLinearMap ≫ ModuleCat.ofHom e'.symm.toLinearMap =
        𝟙 (ModuleCat.of R N) := by ext m; simp
      simpa only [Ext.mk₀_comp_mk₀_assoc, h3, Ext.mk₀_id_comp] using h2
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h1 h3 h
      obtain ⟨n, hn⟩ := h
      have h1' := h1 ⟨n, fun r hr x => hf (by rw [map_smul, hn r hr, map_zero])⟩
      have h3' := h3 ⟨n, fun r hr x => by
        obtain ⟨x, rfl⟩ := hg x
        rw [← map_smul, hn r hr, map_zero]⟩
      rw [Module.length_eq_add_of_exact f g hf hg hfg, add_comm]
      refine le_trans (length_le_add
        (Ext.bilinearCompOfLinear R _ _ (ModuleCat.of R R) 0 4 4 rfl (Ext.mk₀ (ModuleCat.ofHom g)))
        (Ext.bilinearCompOfLinear R _ _ (ModuleCat.of R R) 0 4 4 rfl (Ext.mk₀ (ModuleCat.ofHom f)))
        ?_) (add_le_add h3' h1')
      intro y hy
      exact Ext.contravariant_sequence_exact₂
        (scx_exact f g hf hg (LinearMap.exact_iff.1 hfg).symm) (ModuleCat.of R R) y hy

end general

theorem mm_eq_ker (K : Type u) [Field K] :
    mm K = RingHom.ker (MvPolynomial.constantCoeff (σ := Fin 4) (R := K)) := by
  ext f
  rw [mm, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image, RingHom.mem_ker,
    MvPolynomial.constantCoeff_eq]
  constructor
  · intro h
    by_contra h0
    obtain ⟨i, _, hi⟩ := h 0 (MvPolynomial.mem_support_iff.2 h0)
    exact hi rfl
  · intro h d hd
    by_contra h'
    have : d = 0 := by
      ext i
      by_contra hi
      exact h' ⟨i, trivial, hi⟩
    exact MvPolynomial.mem_support_iff.1 hd (this ▸ h)

instance mm_prime (K : Type u) [Field K] : (mm K).IsPrime := by
  rw [mm_eq_ker]; exact RingHom.ker_isPrime _

theorem ringHyp_loc (K : Type u) [Field K] : RingHyp (Localization.AtPrime (mm K))
    (IsLocalRing.maximalIdeal (Localization.AtPrime (mm K))) := by
  have : IsNoetherianRing (Localization.AtPrime (mm K)) :=
    IsLocalization.isNoetherianRing (mm K).primeCompl _ inferInstance
  refine ringHyp_of_regular ((vars K).map (algebraMap (S K) (Localization.AtPrime (mm K)))) ?_ ?_ ?_
  · exact (vars_weak K).isRegular_of_isLocalization_of_mem _ (mm K)
      (fun r hr => by rw [← ofList_vars]; exact Ideal.subset_span hr)
  · rw [← Ideal.map_ofList, ofList_vars, Localization.AtPrime.map_eq_maximalIdeal]
  · rw [List.length_map, vars_length]

instance ufm_loc (K : Type u) [Field K] :
    UniqueFactorizationMonoid (Localization.AtPrime (mm K)) :=
  UniqueFactorizationMonoid.of_isLocalization (mm K).primeCompl _

theorem not_isField_loc (K : Type u) [Field K] : ¬ IsField (Localization.AtPrime (mm K)) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_of_injective
      (IsLocalization.injective _ (mm K).primeCompl_le_nonZeroDivisors)]
  exact mm_ne_bot K

end CarlssonFour
