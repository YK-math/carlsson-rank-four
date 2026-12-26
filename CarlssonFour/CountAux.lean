module

public import CarlssonFour.Defs

@[expose] public section

/-! Contravariant long exact sequences of `Ext^i(-, R)` and lengths. -/

namespace CarlssonFour
open CategoryTheory

universe u
variable {R : Type u} [CommRing R]

/-- `Ext^i(X, R)` -/
abbrev E (R : Type u) [CommRing R] (i : ℕ) (X : Type u) [AddCommGroup X] [Module R X] : Type u :=
  Abelian.Ext (ModuleCat.of R X) (ModuleCat.of R R) i

/-- length of `Ext^i(X, R)` -/
noncomputable abbrev lE (R : Type u) [CommRing R] (i : ℕ) (X : Type u) [AddCommGroup X]
    [Module R X] : ℕ∞ := Module.length R (E R i X)

variable {X Y T : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup T] [Module R T]

/-- functoriality -/
noncomputable def pull (f : X →ₗ[R] Y) (i : ℕ) : E R i Y →ₗ[R] E R i X :=
  Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ (ModuleCat.ofHom f)) R (ModuleCat.of R R) (zero_add i)

/-- short exact sequence -/
structure SES (f : X →ₗ[R] Y) (g : Y →ₗ[R] T) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective g
  ex : LinearMap.range f = LinearMap.ker g

theorem SES.les {f : X →ₗ[R] Y} {g : Y →ₗ[R] T} (h : SES f g) :
    ∃ δ : ∀ i, E R i X →ₗ[R] E R (i + 1) T,
      (∀ i, Function.Exact (pull g i) (pull f i)) ∧ (∀ i, Function.Exact (pull f i) (δ i)) ∧
      (∀ i, Function.Exact (δ i) (pull g (i + 1))) := by
  have hz : g ∘ₗ f = 0 := by
    ext x
    have : f x ∈ LinearMap.ker g := h.ex ▸ LinearMap.mem_range_self f x
    simpa using this
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by rw [← ModuleCat.ofHom_comp, hz]; rfl)
  have hm : Mono S.f := (ModuleCat.mono_iff_injective _).2 h.inj
  have he : Epi S.g := (ModuleCat.epi_iff_surjective _).2 h.surj
  have hS : S.ShortExact := ⟨(ShortComplex.moduleCat_exact_iff_range_eq_ker S).2 h.ex⟩
  refine ⟨fun i => Abelian.Ext.precompOfLinear hS.extClass R (ModuleCat.of R R) (add_comm 1 i),
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (ShortComplex.ab_exact_iff_function_exact _).1
      (Abelian.Ext.contravariant_sequence_exact₂' hS (ModuleCat.of R R) i)
  · exact (ShortComplex.ab_exact_iff_function_exact _).1
      (Abelian.Ext.contravariant_sequence_exact₁' hS (ModuleCat.of R R) i (i + 1) (add_comm 1 i))
  · exact (ShortComplex.ab_exact_iff_function_exact _).1
      (Abelian.Ext.contravariant_sequence_exact₃' hS (ModuleCat.of R R) i (i + 1) (add_comm 1 i))

/-- `Ext^0(X, R)` is the dual -/
noncomputable def dual0 (X : Type u) [AddCommGroup X] [Module R X] :
    E R 0 X ≃ₗ[R] Module.Dual R X :=
  (Abelian.Ext.linearEquiv₀ (R := R)).trans (ModuleCat.homLinearEquiv (S := R))

theorem dual0_pull (f : X →ₗ[R] Y) (e : E R 0 Y) :
    dual0 X (pull f 0 e) = (dual0 Y e) ∘ₗ f := by
  obtain ⟨a, rfl⟩ := (Abelian.Ext.linearEquiv₀ (R := R)).symm.surjective e
  have : pull f 0 ((Abelian.Ext.linearEquiv₀ (R := R)).symm a) =
      (Abelian.Ext.linearEquiv₀ (R := R)).symm (ModuleCat.ofHom f ≫ a) := by
    simp [pull]
  simp only [dual0, LinearEquiv.trans_apply, this, LinearEquiv.apply_symm_apply]
  rfl

theorem E_zero_of_free (X : Type u) [AddCommGroup X] [Module R X] [Module.Projective R X] {i : ℕ}
    (hi : 1 ≤ i) : lE R i X = 0 := by
  rw [Module.length_eq_zero_iff]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have : Projective (ModuleCat.of R X) := inferInstance
  exact ⟨fun a b => by rw [a.eq_zero_of_projective, b.eq_zero_of_projective]⟩

section zero
variable {M N P Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

theorem length_eq_of_exact4 (a : M →ₗ[R] N) (b : N →ₗ[R] P) (c : P →ₗ[R] Q)
    (h1 : Function.Exact a b) (h2 : Function.Exact b c) (hM : Module.length R M = 0)
    (hQ : Module.length R Q = 0) : Module.length R N = Module.length R P := by
  rw [Module.length_eq_zero_iff] at hM hQ
  refine (LinearEquiv.ofBijective b ⟨?_, fun x => ?_⟩).length_eq
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (h1 x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  · exact (h2 x).1 (Subsingleton.elim _ _)

theorem length_le_of_exact3 (a : M →ₗ[R] N) (b : N →ₗ[R] P)
    (h1 : Function.Exact a b) (hM : Module.length R M = 0) :
    Module.length R N ≤ Module.length R P := by
  rw [Module.length_eq_zero_iff] at hM
  refine Module.length_le_of_injective b ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (h1 x).1 hx
  rw [Subsingleton.elim y 0, map_zero]
end zero

variable {f : X →ₗ[R] Y} {g : Y →ₗ[R] T}

theorem SES.len_YX (h : SES f g) (i : ℕ) (h1 : lE R i T = 0) (h2 : lE R (i + 1) T = 0) :
    lE R i Y = lE R i X := by
  obtain ⟨δ, a, b, c⟩ := h.les
  exact length_eq_of_exact4 _ _ _ (a i) (b i) h1 h2

theorem SES.len_XT (h : SES f g) (i : ℕ) (h1 : lE R i Y = 0) (h2 : lE R (i + 1) Y = 0) :
    lE R i X = lE R (i + 1) T := by
  obtain ⟨δ, a, b, c⟩ := h.les
  exact length_eq_of_exact4 _ _ _ (b i) (c i) h1 h2

theorem SES.len_XT_le (h : SES f g) (i : ℕ) (h1 : lE R i Y = 0) :
    lE R i X ≤ lE R (i + 1) T := by
  obtain ⟨δ, a, b, c⟩ := h.les
  exact length_le_of_exact3 _ _ (b i) h1

theorem lE_congr (e : X ≃ₗ[R] Y) (i : ℕ) (hi : 1 ≤ i) : lE R i X = lE R i Y := by
  have h : SES (T := PUnit.{u + 1}) e.toLinearMap (0 : Y →ₗ[R] PUnit.{u + 1}) :=
    ⟨e.injective, fun x => ⟨0, Subsingleton.elim _ _⟩, by simp⟩
  exact (h.len_YX i (E_zero_of_free _ hi) (E_zero_of_free _ (by omega))).symm

/-- `Ext^1(T, R)` is the cokernel of `Y^* → X^*` for `Y` free. -/
theorem SES.len_one (h : SES f g) [Module.Projective R Y] :
    lE R 1 T = Module.length R (Module.Dual R X ⧸ LinearMap.range (f.dualMap)) := by
  obtain ⟨δ, a, b, c⟩ := h.les
  have hs : Function.Surjective (δ 0) := fun x => by
    have := Module.length_eq_zero_iff.1 (E_zero_of_free (R := R) Y (le_refl 1))
    exact (c 0 x).1 (Subsingleton.elim _ _)
  let e : (E R 0 X ⧸ LinearMap.ker (δ 0)) ≃ₗ[R] E R 1 T :=
    (δ 0).quotKerEquivOfSurjective hs
  have hk : (LinearMap.ker (δ 0)).map (dual0 X).toLinearMap = LinearMap.range f.dualMap := by
    ext φ
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := (b 0 y).1 hy
      exact ⟨dual0 Y z, (dual0_pull f z).symm⟩
    · rintro ⟨ψ, rfl⟩
      refine ⟨pull f 0 ((dual0 Y).symm ψ), (b 0 _).2 ⟨_, rfl⟩, ?_⟩
      have := dual0_pull f ((dual0 Y).symm ψ)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
  refine e.length_eq.symm.trans ?_
  exact (Submodule.Quotient.equiv _ _ (dual0 X) hk).length_eq

/-- if `Ext^1(T)` is finite and not longer than `Ext^1(Y)` then `Y^* → X^*` is onto -/
theorem SES.dual_surj (h : SES f g) (hX : lE R 1 X = 0) (hf : lE R 1 T ≠ ⊤)
    (hl : lE R 1 T ≤ lE R 1 Y) (φ : Module.Dual R X) : ∃ ψ : Module.Dual R Y, ψ ∘ₗ f = φ := by
  obtain ⟨δ, a, b, c⟩ := h.les
  have hs : Function.Surjective (pull g 1) := fun x => by
    have := Module.length_eq_zero_iff.1 hX
    exact (a 1 x).1 (Subsingleton.elim _ _)
  have h1 := Module.length_eq_add_of_exact (LinearMap.ker (pull g 1)).subtype (pull g 1)
    (Submodule.subtype_injective _) hs (LinearMap.exact_subtype_ker_map _)
  have h2 : Module.length R (LinearMap.ker (pull g 1)) = 0 := by
    have h3 : Module.length R (LinearMap.ker (pull g 1)) + lE R 1 Y ≤ 0 + lE R 1 Y := by
      rw [zero_add]; exact h1.symm.le.trans hl
    have h4 : lE R 1 Y ≠ ⊤ := fun h => hf (h1.trans (by rw [show Module.length R (E R 1 Y) = ⊤ from h, add_top]))
    simpa using (ENat.add_le_add_iff_right h4).1 h3
  rw [Module.length_eq_zero_iff] at h2
  have h5 : δ 0 ((dual0 X).symm φ) = 0 := by
    have : δ 0 ((dual0 X).symm φ) ∈ LinearMap.ker (pull g 1) := (c 0 _).2 ⟨_, rfl⟩
    exact congrArg Subtype.val (Subsingleton.elim (⟨_, this⟩ : LinearMap.ker (pull g 1)) 0)
  obtain ⟨z, hz⟩ := (b 0 _).1 h5
  refine ⟨dual0 Y z, ?_⟩
  rw [← dual0_pull, hz, LinearEquiv.apply_symm_apply]

end CarlssonFour
