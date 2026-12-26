module

public import CarlssonFour.ReflModAux

@[expose] public section

/-! Reflexive modules over a factorial ring. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R]

theorem refl_pi (hR : ¬ IsField R) (ι : Type) [Finite ι] : Refl R (ι → R) := by
  intro n g w hg hw
  obtain ⟨k, hk⟩ := ReflModAux.exists_ne_zero g hg
  have h1 : ∀ c, g k ∣ w k c := fun c => ReflModAux.coprime_dvd g hg _ _ fun i => by
    have := congrFun (hw i k) c
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  choose x hx using h1
  refine ⟨x, fun i => funext fun c => mul_left_cancel₀ hk ?_⟩
  have := congrFun (hw k i) c
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this, hx c]; ring

theorem Refl.comap (hR : ¬ IsField R) {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.IsTorsionFree R N] (hM : Refl R M) (f : M →ₗ[R] N) (U : Submodule R N)
  (hU : Refl R U) : Refl R (U.comap f) := by
  intro n g w hg hw
  obtain ⟨k, hk⟩ := ReflModAux.exists_ne_zero g hg
  obtain ⟨x, hx⟩ := hM n g (fun i => (w i : M)) hg fun i j => congrArg Subtype.val (hw i j)
  obtain ⟨u, hu⟩ := hU n g (fun i => ⟨f (w i), (w i).2⟩) hg fun i j => Subtype.ext <| by
    have := congrArg (fun z : U.comap f => f z) (hw i j)
    simpa using this
  have h1 : f x = u := by
    apply smul_right_injective N hk
    have h2 := congrArg Subtype.val (hu k)
    have h3 := congrArg f (hx k)
    simp only [map_smul] at h3
    simpa using h3.symm.trans h2
  exact ⟨⟨x, by rw [Submodule.mem_comap, h1]; exact u.2⟩, fun i => Subtype.ext (hx i)⟩

theorem Refl.free_of_rank_le_one (hR : ¬ IsField R) {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.IsTorsionFree R M] (hM : Refl R M) (h : Module.finrank R M ≤ 1) :
  Module.Free R M := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · obtain ⟨ψ, -, -, -, hψ, -⟩ := ReflModAux.exists_embed 0 h
    have : Subsingleton M := hψ.subsingleton
    infer_instance
  obtain ⟨ψ, r, m, hr, hψ, hm⟩ := ReflModAux.exists_embed 1 h
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hinj : ∀ x y, ψ x 0 = ψ y 0 → x = y := fun x y hxy =>
    hψ (funext fun i => by rwa [Subsingleton.elim i 0])
  have hne : ∃ i, ψ (a i) 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have : (LinearMap.proj 0 ∘ₗ ψ : M →ₗ[R] R) = 0 := LinearMap.ext_on_range ha (by simpa using hc)
    have h2 := LinearMap.congr_fun this (m 0)
    simp [hm] at h2
    exact hr h2
  obtain ⟨d, g, hd, hg, hcop⟩ := ReflModAux.extract (fun i => ψ (a i) 0) hne
  obtain ⟨x, hx⟩ := hM n g a hcop fun i j => hinj _ _ <| by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hg]; ring
  have htop : ∀ y : M, ∃ c : R, c • x = y := by
    intro y
    have : y ∈ Submodule.span R {x} := by
      have h2 : Submodule.span R (Set.range a) ≤ Submodule.span R {x} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hx i]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
      exact h2 (ha ▸ Submodule.mem_top)
    exact Submodule.mem_span_singleton.1 this
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hne
    exact hi (by simp [hx i])
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M x)
    ⟨smul_left_injective R hx0, htop⟩)

theorem Refl.selfDual_of_rank_two (hR : ¬ IsField R) {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.IsTorsionFree R M] (hM : Refl R M) (h : Module.finrank R M = 2) :
  Nonempty (M ≃ₗ[R] Module.Dual R M) := by
  obtain ⟨ψ, r, m, hr, hψ, hm⟩ := ReflModAux.exists_embed 2 h
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let ω : M → M → R := fun x y => ψ x 0 * ψ y 1 - ψ x 1 * ψ y 0
  have hωa : ∀ x y z, ω (x + y) z = ω x z + ω y z := fun x y z => by
    simp only [ω, map_add, Pi.add_apply]; ring
  have hωs : ∀ (c : R) x z, ω (c • x) z = c * ω x z := fun c x z => by
    simp only [ω, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hωc : ∀ x y, ω x y = - ω y x := fun x y => by simp only [ω]; ring
  have hωinj : ∀ x, (∀ y, ω x y = 0) → x = 0 := by
    intro x hx
    have h0 := hx (m 0)
    have h1 := hx (m 1)
    simp [ω, hm, hr] at h0 h1
    exact hψ (funext fun i => by fin_cases i <;> simp [h0, h1])
  -- an element killed by pairing with all generators on the left
  have hdvd : ∀ d : R, (∀ i j, d ∣ ω (a i) (a j)) → ∀ x y, d ∣ ω x y := by
    intro d hd
    have key : ∀ y, (∀ i, d ∣ ω (a i) y) → ∀ x, d ∣ ω x y := by
      intro y hy x
      have hx : x ∈ Submodule.span R (Set.range a) := ha ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hy i
      | zero => simp [ω]
      | add x z _ _ h1 h2 => rw [hωa]; exact dvd_add h1 h2
      | smul c x _ h1 => rw [hωs]; exact h1.mul_left c
    intro x y
    refine key y (fun i => ?_) x
    rw [hωc, dvd_neg]
    exact key (a i) (fun j => hd j i) y
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  have hne : ∃ t, ω (a (e t).1) (a (e t).2) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : ∀ x y, ω x y = 0 := fun x y => zero_dvd_iff.1 <| hdvd 0 (fun i j => by
      have := hc (e.symm (i, j))
      simp only [Equiv.apply_symm_apply] at this
      rw [this]) x y
    have h1 := h0 (m 0) (m 1)
    simp [ω, hm, hr] at h1
  obtain ⟨d, g, hd, hg, hcop⟩ := ReflModAux.extract _ hne
  have hdall := hdvd d fun i j => by
    have := hg (e.symm (i, j))
    simp only [Equiv.apply_symm_apply] at this
    exact ⟨_, this⟩
  choose ω' hω' using hdall
  let B : M →ₗ[R] Module.Dual R M := LinearMap.mk₂ R ω'
    (fun x y z => mul_left_cancel₀ hd (by rw [mul_add, ← hω', ← hω', ← hω', hωa]))
    (fun c x z => mul_left_cancel₀ hd (by
      rw [smul_eq_mul, mul_left_comm, ← hω', ← hω', hωs]))
    (fun x y z => mul_left_cancel₀ hd (by
      rw [mul_add, ← hω', ← hω', ← hω', hωc, hωa, hωc y, hωc z]; ring))
    (fun c x z => mul_left_cancel₀ hd (by
      rw [smul_eq_mul, mul_left_comm, ← hω', ← hω', hωc, hωs, hωc z]; ring))
  have hB : ∀ x y, d * B x y = ω x y := fun x y => (hω' x y).symm
  have hBg : ∀ t, B (a (e t).1) (a (e t).2) = g t := fun t =>
    mul_left_cancel₀ hd (by rw [hB]; exact hg t)
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hωinj x fun y => by rw [← hB, hx]; simp
  have hrel : ∀ (φ : Module.Dual R M) x y z,
      B (φ y • x - φ x • y) z = B x y * φ z := by
    intro φ x y z
    have h1 : ω x y • z + ω y z • x + ω z x • y = 0 := by
      apply hψ
      ext i
      fin_cases i <;> simp [ω] <;> ring
    have h2 := congrArg φ h1
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at h2
    apply mul_left_cancel₀ hd
    rw [hB, sub_eq_add_neg, ← neg_smul, hωa, hωs, hωs, ← mul_assoc, hB]
    rw [hωc z x] at h2
    linear_combination -h2
  refine ⟨LinearEquiv.ofBijective B ⟨hBinj, fun φ => ?_⟩⟩
  obtain ⟨x, hx⟩ := hM (n * n) g
    (fun t => φ (a (e t).2) • a (e t).1 - φ (a (e t).1) • a (e t).2) hcop
    (fun i j => hBinj <| LinearMap.ext fun z => by
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hrel, hrel, hBg, hBg]
      simp only [smul_eq_mul]; ring)
  obtain ⟨t, ht⟩ := ReflModAux.exists_ne_zero g hcop
  refine ⟨x, LinearMap.ext fun z => mul_left_cancel₀ ht ?_⟩
  have h1 := LinearMap.congr_fun (congrArg B (hx t)) z
  rw [hrel, hBg, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  exact h1.symm

end CarlssonFour
