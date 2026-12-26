module

public import CarlssonFour.Defs

@[expose] public section

/-! Vanishing of Ext against torsion modules. -/

open Matrix CategoryTheory Abelian

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

section general
variable {R : Type u} [CommRing R] {I : Ideal R}
variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]

/-- the short complex of a short exact sequence of modules -/
abbrev scx (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hfg : LinearMap.range f = LinearMap.ker g) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    ext x
    have : f x ∈ LinearMap.ker g := hfg ▸ ⟨x, rfl⟩
    simpa using this)

theorem scx_exact (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g) :
    (scx f g hfg).ShortExact where
  exact := ModuleCat.shortComplex_exact _ (LinearMap.exact_iff.2 hfg.symm)
  mono_f := (ModuleCat.mono_iff_injective _).2 hf
  epi_g := (ModuleCat.epi_iff_surjective _).2 hg

theorem Dep.of_subsingleton (k : ℕ) [Subsingleton T] : Dep I k T := by
  intro L _ _ _ _ i _
  have hz : Limits.IsZero (ModuleCat.of R T) := ModuleCat.isZero_of_subsingleton _
  refine ⟨fun a b => ?_⟩
  rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, hz.eq_of_src (𝟙 (ModuleCat.of R T)) 0]
  simp

theorem ext_lift (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    {Z : Type u} [AddCommGroup Z] [Module R Z]
    (h : Subsingleton (Ext (ModuleCat.of R T) (ModuleCat.of R Z) 1)) (a : X →ₗ[R] Z) :
    ∃ b : Y →ₗ[R] Z, b ∘ₗ f = a := by
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (scx_exact f g hf hg hfg) (ModuleCat.of R Z)
    (Ext.mk₀ (ModuleCat.ofHom a)) (n₁ := 1) rfl (Subsingleton.elim _ _)
  obtain ⟨b, rfl⟩ := Ext.addEquiv₀.symm.surjective x
  refine ⟨b.hom, ?_⟩
  have h2 : Ext.mk₀ (ModuleCat.ofHom f ≫ b) = Ext.mk₀ (ModuleCat.ofHom a) := by
    rw [← hx, Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀]
  have h3 := (Ext.homEquiv₀ (C := ModuleCat.{u} R)).symm.injective h2
  exact congrArg ModuleCat.Hom.hom h3

theorem supp_of_tors [IsNoetherianRing R] (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Finite R L] (h : Tors I L) :
    Module.support R L ⊆ PrimeSpectrum.zeroLocus (I : Set R) := by
  obtain ⟨N, hN⟩ := h
  rw [Module.support_eq_zeroLocus]
  intro p hp
  have h1 : I ^ N ≤ p.asIdeal := fun r hr =>
    hp (Module.mem_annihilator.2 (hN r hr))
  exact p.2.le_of_pow_le h1

theorem dep_of_regular [IsNoetherianRing R] (hI : I ≠ ⊤) (rs : List R) (mem : ∀ r ∈ rs, r ∈ I)
    (reg : RingTheory.Sequence.IsRegular R rs) : Dep I rs.length R := by
  intro L _ _ _ hL
  exact ModuleCat.subsingleton_ext_of_exists_isRegular I (ModuleCat.of R L) (supp_of_tors L hL)
    (ModuleCat.of R R) (lt_top_iff_ne_top.2 (by
      show I • (⊤ : Submodule R R) ≠ ⊤
      simpa using hI)) rs mem reg

end general

section poly
variable (K : Type u) [Field K]

/-- the variables as a list -/
noncomputable def vars : List (S K) := List.ofFn fun i : Fin 4 => MvPolynomial.X i

theorem vars_length : (vars K).length = 4 := List.length_ofFn

theorem vars_getElem (i : ℕ) (_h : i < (vars K).length) (h' : i < 4) :
    (vars K)[i] = MvPolynomial.X ⟨i, h'⟩ := by
  unfold vars; exact List.getElem_ofFn _

theorem ofList_vars : Ideal.ofList (vars K) = mm K := by
  unfold Ideal.ofList mm vars
  congr 1
  ext x
  exact List.mem_ofFn

theorem mm_ne_top : mm K ≠ ⊤ := by
  intro h
  have h1 : (1 : S K) ∈ mm K := h ▸ trivial
  rw [mm, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image] at h1
  obtain ⟨i, _, hi⟩ := h1 0 (by simp)
  simp at hi

theorem vars_weak : RingTheory.Sequence.IsWeaklyRegular (S K) (vars K) := by
  refine ⟨fun i hi => ?_⟩
  have hl : (vars K).length = 4 := vars_length K
  have h4 : i < 4 := hl ▸ hi
  have hx : (vars K)[i] = MvPolynomial.X ⟨i, h4⟩ := vars_getElem K i hi h4
  have hJ : Ideal.ofList ((vars K).take i) =
      Ideal.span (MvPolynomial.X '' {j : Fin 4 | (j : ℕ) < i}) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, Set.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [lt_min_iff, hl] at hj
      exact ⟨⟨j, hj.2⟩, hj.1, (vars_getElem K j (hj.2.trans_eq hl.symm) hj.2).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by rw [lt_min_iff, hl]; exact ⟨hj, j.2⟩, vars_getElem K j (j.2.trans_eq hl.symm) j.2⟩
  change IsSMulRegular (S K ⧸ Ideal.ofList (List.take i (vars K)) • (⊤ : Ideal (S K))) ((vars K)[i])
  rw [hx, hJ]
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro m
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ m
  intro h
  rw [← map_smul] at h
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top] at h ⊢
  rw [MvPolynomial.mem_ideal_span_X_image] at h ⊢
  intro d hd
  obtain ⟨j, hj, hj'⟩ := h (Finsupp.single ⟨i, h4⟩ 1 + d) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hd)
  refine ⟨j, hj, ?_⟩
  have : (⟨i, h4⟩ : Fin 4) ≠ j := by rintro rfl; exact lt_irrefl i hj
  simpa [Finsupp.single_apply, this] using hj'

theorem vars_reg : RingTheory.Sequence.IsRegular (S K) (vars K) := by
  refine ⟨vars_weak K, ?_⟩
  rw [ofList_vars]
  simpa using (mm_ne_top K).symm

theorem dep_S : Dep (mm K) 4 (S K) := by
  have h := dep_of_regular (mm_ne_top K) (vars K)
    (fun r hr => by rw [← ofList_vars]; exact Ideal.subset_span hr) (vars_reg K)
  simpa [vars] using h

theorem mm_ne_bot : mm K ≠ ⊥ := by
  intro h
  have : (MvPolynomial.X 0 : S K) ∈ mm K := Ideal.subset_span ⟨0, rfl⟩
  rw [h] at this
  exact MvPolynomial.X_ne_zero (R := K) (0 : Fin 4) this

theorem not_isField_S : ¬ IsField (S K) := by
  rw [Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top]
  exact ⟨mm K, bot_lt_iff_ne_bot.2 (mm_ne_bot K), lt_top_iff_ne_top.2 (mm_ne_top K)⟩

end poly

variable {R : Type u} [CommRing R] {I : Ideal R}
variable [IsNoetherianRing R]

section
variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]
omit [IsNoetherianRing R] in
theorem dep_mid {k : ℕ} (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hX : Dep I k X) (hT : Dep I k T) : Dep I k Y := by
  intro L _ _ _ hL i hi
  have h1 := hX L hL i hi
  have h3 := hT L hL i hi
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ (ModuleCat.of R L)
    (scx_exact f g hf hg hfg) x (h3.elim _ _)
  rw [h1.elim y 0, Ext.zero_comp]

omit [IsNoetherianRing R] in
theorem dep_equiv {k : ℕ} (e : X ≃ₗ[R] Y) (hX : Dep I k X) : Dep I k Y :=
  dep_mid (T := PUnit.{u+1}) e.toLinearMap 0 e.injective (fun x => ⟨0, Subsingleton.elim _ _⟩)
    (by rw [LinearMap.ker_zero]; exact e.range) hX (Dep.of_subsingleton k)
end

theorem Dep.free {k : ℕ} (h : Dep I k R) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : Dep I k M := by
  have key : ∀ n : ℕ, Dep I k (Fin n → R) := by
    intro n
    induction n with
    | zero => exact Dep.of_subsingleton k
    | succ n ih =>
      refine dep_mid (LinearMap.single R (fun _ : Fin (n + 1) => R) 0)
        (LinearMap.funLeft R R Fin.succ) (Pi.single_injective (M := fun _ : Fin (n + 1) => R) 0) ?_ ?_ h ih
      · exact LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.succ_injective n)
      · ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply]
        constructor
        · rintro ⟨y, hy⟩ i
          rw [← hy]; simp
        · intro hx
          refine ⟨x 0, fun i => ?_⟩
          refine Fin.cases (by simp) (fun i => ?_) i
          rw [hx i]; simp
  let b := Module.Free.chooseBasis R M
  exact dep_equiv ((LinearEquiv.funCongrLeft R R (Fintype.equivFin _)).trans b.equivFun.symm) (key _)

variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]
theorem Dep.sub {k : ℕ} (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hY : Dep I (k + 1) Y) (hT : Dep I k T) : Dep I (k + 1) X := by
  intro L _ _ _ hL i hi
  have h2 := hY L hL i hi
  have se := scx_exact f g hf hg hfg
  refine subsingleton_of_forall_eq 0 fun x => ?_
  cases i with
  | zero =>
    have := se.mono_f
    exact Ext.postcomp_mk₀_injective_of_mono (ModuleCat.of R L) (scx f g hfg).f (h2.elim _ _)
  | succ j =>
    have h3 := hT L hL j (by omega)
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R L) se x (h2.elim _ _) rfl
    rw [h3.elim y 0, Ext.zero_comp]
theorem Dep.mid {k : ℕ} (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hX : Dep I k X) (hT : Dep I k T) : Dep I k Y := dep_mid f g hf hg hfg hX hT
theorem Dep.quot {k : ℕ} (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    (hX : Dep I (k + 1) X) (hY : Dep I k Y) : Dep I k T := by
  intro L _ _ _ hL i hi
  have h2 := hY L hL i hi
  have h1 := hX L hL (i + 1) (by omega)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R L)
    (scx_exact f g hf hg hfg) x rfl (h1.elim _ _)
  rw [h2.elim y 0, Ext.zero_comp]
/-- extension over a torsion cokernel -/
theorem Dep.extend_two [Module.Finite R Y] (hT : Dep I 2 T) (i : X →ₗ[R] Y)
    (hi : Function.Injective i) (hc : Tors I (Y ⧸ LinearMap.range i)) (f : X →ₗ[R] T) :
    ∃ g : Y →ₗ[R] T, g ∘ₗ i = f :=
  ext_lift i (LinearMap.range i).mkQ hi (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm
    (hT _ hc 1 (by omega)) f
/-- extension when the cokernel is cofinite in a free module -/
theorem Dep.extend_three (hT : Dep I 3 T) {U : Type u} [AddCommGroup U] [Module R U]
    [Module.Free R U] [Module.Finite R U] (i : X →ₗ[R] Y) (hi : Function.Injective i)
    (π : Y →ₗ[R] U) (h : LinearMap.range i = LinearMap.ker π)
    (hc : Tors I (U ⧸ LinearMap.range π)) (f : X →ₗ[R] T) : ∃ g : Y →ₗ[R] T, g ∘ₗ i = f := by
  have h2 := hT _ hc 2 (by omega)
  refine ext_lift i π.rangeRestrict hi π.surjective_rangeRestrict
    (by rw [h, LinearMap.ker_rangeRestrict]) ?_ f
  have se := scx_exact (LinearMap.range π).subtype (LinearMap.range π).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (by simp)
  have hp : Projective (ModuleCat.of R U) := inferInstance
  have h1 : Subsingleton (Ext (ModuleCat.of R U) (ModuleCat.of R T) 1) :=
    HasProjectiveDimensionLT.subsingleton _ 1 1 le_rfl _
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ se (ModuleCat.of R T) x (n₁ := 2) rfl
    (h2.elim _ _)
  rw [h1.elim y 0, Ext.comp_zero]
theorem Dep.eq_top [IsDomain R] [Module.IsTorsionFree R Y] [Module.Finite R Y] (hI : I ≠ ⊥)
    (G : Submodule R Y) (hG : Dep I 2 G) (hc : Tors I (Y ⧸ G)) : G = ⊤ := by
  obtain ⟨r, hr⟩ := hG.extend_two G.subtype G.subtype_injective
    (by rwa [Submodule.range_subtype]) LinearMap.id
  obtain ⟨N, hN⟩ := hc
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero N hI)
  rw [eq_top_iff]
  intro y _
  have h1 : s • y ∈ G := by
    have := hN s hs (G.mkQ y)
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have h2 : r (s • y) = ⟨s • y, h1⟩ := LinearMap.congr_fun hr ⟨s • y, h1⟩
  have h3 : s • (r y : Y) = s • y := by
    rw [map_smul] at h2
    exact congrArg Subtype.val h2
  have h4 : (r y : Y) = y := smul_right_injective Y hs0 h3
  rw [← h4]; exact (r y).2

end CarlssonFour
