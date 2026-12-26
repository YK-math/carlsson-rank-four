module

public import CarlssonFour.CountAux2
public import CarlssonFour.ReflMod

@[expose] public section

/-! Self-dual modules and the key surjectivity statement. -/

open Matrix

namespace CarlssonFour

universe u

variable {R : Type u} [CommRing R]

theorem finrank_quot_zero [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (h : Tors I M) : Module.finrank R M = 0 := by
  rw [Module.finrank_eq_zero_iff_isTorsion]
  obtain ⟨N, hN⟩ := h
  obtain ⟨r, hr, h0⟩ := exists_ne hI N
  exact fun {x} => ⟨⟨r, mem_nonZeroDivisors_of_ne_zero h0⟩, hN r hr x⟩

/-- a self-dual module is reflexive -/
theorem eval_surj [IsDomain R] [IsNoetherianRing R] {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (e : M ≃ₗ[R] Module.Dual R M) (y : Module.Dual R (Module.Dual R M)) :
    ∃ x : M, ∀ ψ : Module.Dual R M, y ψ = ψ x := by
  let ev : M →ₗ[R] Module.Dual R (Module.Dual R M) := Module.Dual.eval R M
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply e.injective
    rw [map_zero]
    ext m
    exact LinearMap.congr_fun hx ((Module.Dual.eval R M m) ∘ₗ e.toLinearMap)
  have hfin : Module.Finite R (Module.Dual R (Module.Dual R M)) :=
    Module.Finite.equiv (e.trans e.dualMap.symm)
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range ev)
  have h2 : Module.finrank R (LinearMap.range ev) = Module.finrank R M :=
    (LinearEquiv.ofInjective ev hinj).finrank_eq.symm
  have h3 : Module.finrank R M = Module.finrank R (Module.Dual R (Module.Dual R M)) :=
    (e.trans e.dualMap.symm).finrank_eq
  have h4 : Module.finrank R (Module.Dual R (Module.Dual R M) ⧸ LinearMap.range ev) = 0 := by omega
  rw [Module.finrank_eq_zero_iff_isTorsion] at h4
  have key : ∀ (Θ : Module.Dual R (Module.Dual R (Module.Dual R M))) (z), Θ z = z (Θ ∘ₗ ev) := by
    intro Θ z
    obtain ⟨⟨d, hd⟩, h5⟩ := @h4 ((LinearMap.range ev).mkQ z)
    have h5 : (LinearMap.range ev).mkQ (d • z) = 0 := by rw [map_smul]; exact h5
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h5
    obtain ⟨m, hm⟩ := h5
    apply mul_left_cancel₀ (nonZeroDivisors.ne_zero hd)
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← LinearMap.smul_apply, ← hm]
    rfl
  let Θ : Module.Dual R (Module.Dual R (Module.Dual R M)) := y ∘ₗ e.toLinearMap.dualMap
  refine ⟨e.symm (Θ ∘ₗ ev), fun ψ => ?_⟩
  have := key Θ (ψ ∘ₗ e.symm.toLinearMap)
  refine Eq.trans ?_ this
  show y ψ = y _
  congr 1
  ext m
  simp

theorem key_surj [IsDomain R] [IsNoetherianRing R] {I : Ideal R} (hR : RingHyp R I)
    {Z N U : Type u} [AddCommGroup Z] [Module R Z] [Module.Finite R Z]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    [AddCommGroup U] [Module R U] [Module.Finite R U] [Module.Free R U]
    (ι : Z →ₗ[R] N) (π : N →ₗ[R] U) (hι : Function.Injective ι)
    (hex : LinearMap.range ι = LinearMap.ker π) (hc : Tors I (U ⧸ LinearMap.range π))
    (e : N ≃ₗ[R] Module.Dual R N) (h1 : lE R 1 (Module.Dual R Z) ≤ lE R 1 Z)
    (h2 : lE R 1 Z ≠ ⊤) : Function.Surjective π := by
  have s1 : SES ι π.rangeRestrict := ⟨hι, LinearMap.surjective_rangeRestrict _, by
    rw [LinearMap.ker_rangeRestrict, hex]⟩
  have s2 : SES (LinearMap.range π).subtype (LinearMap.range π).mkQ :=
    ⟨Submodule.subtype_injective _, Submodule.mkQ_surjective _, by
      rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩
  have hU : ∀ i, 1 ≤ i → lE R i U = 0 := fun i hi => E_zero_of_free _ hi
  have a1 : lE R 1 (LinearMap.range π) = 0 :=
    (s2.len_XT 1 (hU _ (by norm_num)) (hU _ (by norm_num))).trans (hR.lE_tors _ hc (by norm_num))
  have a2 : lE R 2 (LinearMap.range π) = 0 :=
    (s2.len_XT 2 (hU _ (by norm_num)) (hU _ (by norm_num))).trans (hR.lE_tors _ hc (by norm_num))
  have a3 : lE R 1 N = lE R 1 Z := s1.len_YX 1 a1 a2
  have hI := hR.ne_bot
  have s3 : SES π.dualMap ι.dualMap := by
    refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      exact fun ψ hψ => ext_unique hI π hc ψ hψ
    · intro ψ
      obtain ⟨g, hg⟩ := (hR.dep.mono (l := 3) (by norm_num)).extend_three ι hι π hex hc ψ
      exact ⟨g, hg⟩
    · ext φ
      constructor
      · rintro ⟨ψ, rfl⟩
        refine LinearMap.ext fun z => ?_
        have : ι z ∈ LinearMap.ker π := hex ▸ LinearMap.mem_range_self ι z
        show ψ (π (ι z)) = 0
        rw [LinearMap.mem_ker.1 this, map_zero]
      · intro hφ
        refine (hR.dep.mono (l := 2) (by norm_num)).ext_range π hc φ ?_
        rw [← hex]
        rintro _ ⟨z, rfl⟩
        exact LinearMap.congr_fun hφ z
  intro w
  obtain ⟨θ, hθ⟩ := s3.dual_surj (E_zero_of_free _ le_rfl) (ne_top_of_le_ne_top h2 h1)
    (by rw [← lE_congr e 1 le_rfl, a3]; exact h1) (Module.Dual.eval R U w)
  obtain ⟨x, hx⟩ := eval_surj e θ
  refine ⟨x, ?_⟩
  apply (Module.evalEquiv R U).injective
  ext ψ
  exact (hx (ψ ∘ₗ π)).symm.trans (LinearMap.congr_fun hθ ψ)

theorem Refl.of_equiv {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Refl R M) (e : M ≃ₗ[R] N) : Refl R N := by
  intro n g w hg hw
  obtain ⟨x, hx⟩ := h n g (fun i => e.symm (w i)) hg fun i j => by
    rw [← map_smul, ← map_smul, hw]
  exact ⟨e x, fun i => by rw [← map_smul, ← hx, LinearEquiv.apply_symm_apply]⟩

theorem refl_bot {M : Type*} [AddCommGroup M] [Module R M] : Refl R (⊥ : Submodule R M) :=
  fun _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩

theorem selfDual_of_free (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Free R M] : Nonempty (M ≃ₗ[R] Module.Dual R M) := by
  classical
  exact ⟨(Module.Free.chooseBasis R M).toDualEquiv⟩

/-- a reflexive module with a free quotient of corank at most two is self-dual -/
theorem selfDual_of_quot [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    (hF : ¬ IsField R) {N T : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.IsTorsionFree R N] (hN : Refl R N) [AddCommGroup T] [Module R T] [Module.Finite R T]
    [Module.Free R T] (q : N →ₗ[R] T) (hq : Function.Surjective q)
    (h : Module.finrank R N ≤ Module.finrank R T + 2) : Nonempty (N ≃ₗ[R] Module.Dual R N) := by
  have h0 : Refl R (LinearMap.ker q) := hN.comap hF q ⊥ refl_bot
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker q)
  rw [(q.quotKerEquivOfSurjective hq).finrank_eq] at h1
  obtain ⟨e0⟩ : Nonempty (LinearMap.ker q ≃ₗ[R] Module.Dual R (LinearMap.ker q)) := by
    by_cases h2 : Module.finrank R (LinearMap.ker q) ≤ 1
    · have := h0.free_of_rank_le_one hF h2
      exact selfDual_of_free _
    · exact h0.selfDual_of_rank_two hF (by omega)
  obtain ⟨e1⟩ := selfDual_of_free (R := R) T
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let e : N ≃ₗ[R] LinearMap.ker q × T := ((LinearMap.exact_subtype_ker_map q).splitSurjectiveEquiv
    (Submodule.subtype_injective _) ⟨s, hs⟩).1
  exact ⟨e.trans ((e0.prodCongr e1).trans ((Module.dualProdDualEquivDual R _ _).trans e.dualMap))⟩

theorem prod_mem_smul {I : Ideal R} {j b : ℕ} (v : Fin j → R) (hv : ∀ i, v i ∈ I) :
    ((v, 0) : (Fin j → R) × (Fin b → R)) ∈
      I • (⊤ : Submodule R ((Fin j → R) × (Fin b → R))) := by
  have : ((v, 0) : (Fin j → R) × (Fin b → R)) =
      ∑ i, v i • ((Pi.single i 1, 0) : (Fin j → R) × (Fin b → R)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_sum]; simp
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hv i) trivial

end CarlssonFour
