module

public import CarlssonFour.Defs

@[expose] public section

/-! Auxiliary lemmas for `ReflMod`. -/

namespace CarlssonFour.ReflModAux

universe u

set_option linter.unusedSectionVars false

variable {R : Type u} [CommRing R] [IsDomain R]

section
variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M]

theorem exists_embed (k : ℕ) (h : Module.finrank R M = k) :
    ∃ (ψ : M →ₗ[R] (Fin k → R)) (r : R) (m : Fin k → M), r ≠ 0 ∧ Function.Injective ψ ∧
      ∀ i, ψ (m i) = r • Pi.single i 1 := by
  obtain ⟨m, hm⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := M) h.ge
  set P := Submodule.span R (Set.range m) with hP
  have h1 : Module.finrank R P = k := by
    rw [hP, finrank_span_eq_card hm, Fintype.card_fin]
  have h2 : Module.finrank R (M ⧸ P) = 0 := by
    have := Submodule.finrank_quotient_add_finrank P
    omega
  have h3 : Module.IsTorsion R (M ⧸ P) := Module.finrank_eq_zero_iff_isTorsion.1 h2
  obtain ⟨r, hr1, hr2⟩ := Set.nonempty_def.1 (Submodule.annihilator_top_inter_nonZeroDivisors h3)
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr2
  have hmem : ∀ x : M, r • x ∈ P := by
    intro x
    have := Submodule.mem_annihilator.1 hr1 (Submodule.Quotient.mk x) trivial
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  let b : Module.Basis (Fin k) R P := Module.Basis.span hm
  let f : M →ₗ[R] P := (LinearMap.lsmul R M r).codRestrict P hmem
  refine ⟨b.equivFun.toLinearMap ∘ₗ f, r, m, hr0, ?_, ?_⟩
  · intro x y hxy
    have h4 : f x = f y := b.equivFun.injective hxy
    have h5 : r • x = r • y := congrArg Subtype.val h4
    exact smul_right_injective M hr0 h5
  · intro i
    have : f (m i) = r • b i := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Module.Basis.coe_span_apply]
      rfl
    simp only [LinearMap.comp_apply, this, map_smul]
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
end

variable [UniqueFactorizationMonoid R]

theorem coprime_dvd {n : ℕ} (g : Fin n → R) (hg : ∀ d : R, (∀ i, d ∣ g i) → IsUnit d)
    (a b : R) (h : ∀ i, a ∣ g i * b) : a ∣ b := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : StrongNormalizedGCDMonoid R := UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R
  have h1 : a ∣ Finset.univ.gcd fun i => g i * b := Finset.dvd_gcd fun i _ => h i
  rw [Finset.gcd_mul_right] at h1
  have h2 : IsUnit (Finset.univ.gcd g) := hg _ fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have h3 := h1.trans (mul_dvd_mul_left _ (normalize_dvd_iff.2 (dvd_refl b)))
  exact (h2.dvd_mul_left).1 h3

theorem extract {n : ℕ} (f : Fin n → R) (hf : ∃ i, f i ≠ 0) :
    ∃ (d : R) (g : Fin n → R), d ≠ 0 ∧ (∀ i, f i = d * g i) ∧
      ∀ e : R, (∀ i, e ∣ g i) → IsUnit e := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : StrongNormalizedGCDMonoid R := UniqueFactorizationMonoid.toStrongNormalizedGCDMonoid R
  obtain ⟨i, hi⟩ := hf
  obtain ⟨g, h1, h2⟩ := Finset.extract_gcd f (s := Finset.univ) ⟨i, Finset.mem_univ i⟩
  refine ⟨_, g, ?_, fun i => h1 i (Finset.mem_univ i), fun e he => ?_⟩
  · intro h
    exact hi (Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i))
  · exact isUnit_of_dvd_one (h2 ▸ Finset.dvd_gcd fun i _ => he i)

omit [UniqueFactorizationMonoid R] in
theorem exists_ne_zero {n : ℕ} (g : Fin n → R) (hg : ∀ d : R, (∀ i, d ∣ g i) → IsUnit d) :
    ∃ i, g i ≠ 0 := by
  by_contra h
  push Not at h
  exact not_isUnit_zero (hg 0 fun i => (h i).symm ▸ dvd_refl _)

end CarlssonFour.ReflModAux
