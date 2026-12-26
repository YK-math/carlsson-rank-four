module

public import CarlssonFour.Homol
public import CarlssonFour.ReflMod
public import CarlssonFour.CountAux3

@[expose] public section

/-! The counting lemma. -/

open Matrix

namespace CarlssonFour

universe u

/-- (5) in the paper. -/
theorem count {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R] (hR : RingHyp R (IsLocalRing.maximalIdeal R)) {n j b : ℕ}
  {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hG : Good R (IsLocalRing.maximalIdeal R) n A B)
  (φ : Fin j → Fin (2 * n)) (hφ : Function.Injective φ)
  (U : Submodule R (Fin (2 * n) → R)) [Module.Free R U] (hU : U ≤ LinearMap.ker B.mulVecLin)
  (hU' : ¬ U ≤ LinearMap.range A.mulVecLin) (hAU : ∀ i, A.col (φ i) ∈ U)
  (ρ : Matrix (Fin b) (Fin (2 * n)) R) (hρ : ρ * A = 0) (σ : Matrix (Fin (2 * n)) (Fin b) R)
  (hσ : ρ * σ = 1) : j + b + 3 ≤ n + Module.finrank R U := by
  by_contra hlt
  have hI := hR.ne_bot
  have hF : ¬ IsField R := fun h => hI (IsLocalRing.isField_iff_maximalIdeal_eq.1 h)
  let N : Submodule R (Fin (2 * n) → R) := U.comap A.mulVecLin
  have hZN : LinearMap.ker A.mulVecLin ≤ N := fun x hx => by
    show A.mulVecLin x ∈ U
    rw [LinearMap.mem_ker.1 hx]; exact U.zero_mem
  let ι : LinearMap.ker A.mulVecLin →ₗ[R] N := Submodule.inclusion hZN
  have hι : Function.Injective ι := Submodule.inclusion_injective _
  let π : N →ₗ[R] U := A.mulVecLin.restrict (fun _ hx => hx)
  have hπ : ∀ x : N, (π x).1 = A *ᵥ x.1 := fun _ => rfl
  have hex : LinearMap.range ι = LinearMap.ker π := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
    · intro hx
      exact ⟨⟨x.1, congrArg Subtype.val hx⟩, rfl⟩
  have hc : Tors (IsLocalRing.maximalIdeal R) (U ⧸ LinearMap.range π) := by
    obtain ⟨M, hM⟩ := hG.tors
    refine ⟨M, fun r hr y => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨-, G, G', h1⟩ := hM r hr
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h2 := congrArg (fun M => M *ᵥ x.1) h1
    have h3 : B *ᵥ x.1 = 0 := hU x.2
    simp only [add_mulVec, ← mulVec_mulVec, h3, mulVec_zero, add_zero, smul_mulVec,
      one_mulVec] at h2
    refine ⟨⟨G *ᵥ x.1, ?_⟩, Subtype.ext h2⟩
    show A *ᵥ (G *ᵥ x.1) ∈ U
    rw [h2]
    exact U.smul_mem r x.2
  -- the functional extending `B q ↦ ρ q`
  have hDb : Dep (IsLocalRing.maximalIdeal R) 4 (Fin b → R) := hR.dep.free _
  have hker : LinearMap.ker hG.cor ≤ LinearMap.ker ρ.mulVecLin := by
    intro x hx
    have hx : x ∈ LinearMap.ker B.mulVecLin := congrArg Subtype.val hx
    have := ext_unique hI hG.swap.cor hG.swap.tors_cor
      (ρ.mulVecLin ∘ₗ (LinearMap.ker B.mulVecLin).subtype) (LinearMap.ext fun y => by
        show ρ *ᵥ (A *ᵥ y) = 0
        rw [mulVec_mulVec, hρ, zero_mulVec])
    exact LinearMap.congr_fun this ⟨x, hx⟩
  obtain ⟨ψ, hψ⟩ := (hDb.mono (l := 2) (by norm_num)).ext_range hG.cor hG.tors_cor _ hker
  obtain ⟨ρ', hρ'⟩ := (hDb.mono (l := 3) (by norm_num)).extend_three ι hι π hex hc ψ
  have hρB : ∀ x, ρ' (ι (hG.cor x)) = ρ *ᵥ x := fun x =>
    (LinearMap.congr_fun hρ' _).trans (LinearMap.congr_fun hψ x)
  let q : N →ₗ[R] (Fin j → R) × (Fin b → R) :=
    ((LinearMap.funLeft R R φ) ∘ₗ N.subtype).prod ρ'
  have hq1 : ∀ c : Fin b → R, ((0, c) : (Fin j → R) × (Fin b → R)) ∈
      LinearMap.range q ⊔ IsLocalRing.maximalIdeal R • ⊤ := by
    intro c
    let x := ι (hG.cor (σ *ᵥ c))
    have hx : ∀ i, x.1 i ∈ IsLocalRing.maximalIdeal R := fun i => by
      show ∑ k, B i k * (σ *ᵥ c) k ∈ _
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hG.memB i k)
    have : ((0, c) : (Fin j → R) × (Fin b → R)) = q x + ((fun i => -x.1 (φ i)), 0) := by
      refine Prod.ext ?_ ?_
      · ext i
        show (0 : R) = x.1 (φ i) + -x.1 (φ i)
        ring
      · show c = ρ' x + 0
        rw [hρB, mulVec_mulVec, hσ, one_mulVec, add_zero]
    rw [this]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (prod_mem_smul _ fun i => neg_mem (hx _))
  have he : ∀ i, (Pi.single (φ i) 1 : Fin (2 * n) → R) ∈ N := fun i => by
    show A *ᵥ _ ∈ U
    rw [mulVec_single_one]
    exact hAU i
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal R)
      Module.Finite.fg_top (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
    rintro ⟨a, c⟩ -
    let x : N := ∑ i, a i • ⟨_, he i⟩
    have hx : ∀ k, x.1 (φ k) = a k := by
      intro k
      simp only [x, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, hφ.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    have : ((a, c) : (Fin j → R) × (Fin b → R)) = q x + (0, c - ρ' x) := by
      refine Prod.ext ?_ ?_
      · ext i
        show a i = x.1 (φ i) + 0
        rw [hx, add_zero]
      · show c = ρ' x + (c - ρ' x)
        abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ _)) (hq1 _)
  -- ranks
  have r1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
  have r2 := Submodule.finrank_quotient_add_finrank (LinearMap.range π)
  rw [finrank_quot_zero hI hc] at r2
  rw [π.quotKerEquivRange.finrank_eq, ← hex, ← (LinearEquiv.ofInjective ι hι).finrank_eq,
    hG.rkA] at r1
  have r3 : Module.finrank R ((Fin j → R) × (Fin b → R)) = j + b := by simp
  have hUr : Refl R U :=
    (refl_pi hF (Fin (Module.finrank R U))).of_equiv (Module.finBasis R U).equivFun.symm
  have hNr : Refl R N := (refl_pi hF (Fin (2 * n))).comap hF A.mulVecLin U hUr
  obtain ⟨e⟩ := selfDual_of_quot hF hNr q hq (by omega)
  have hs := key_surj hR ι π hι hex hc e (hG.len_dual_le hR) (hG.len_ext_ker_ne_top hR)
  refine hU' fun u hu => ?_
  obtain ⟨x, hx⟩ := hs ⟨u, hu⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

end CarlssonFour
