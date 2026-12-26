module

public import CarlssonFour.Graded

@[expose] public section

/-! The main theorem. -/

open Matrix Module CategoryTheory
open scoped ModuleCat

namespace CarlssonFour

universe u v

section deg
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {V : Type v} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k (Ea p)) V]
  [IsScalarTower k (MonoidAlgebra k (Ea p)) V] {n : ℕ}
  (β : Basis (Fin n) (MonoidAlgebra k (Ea p)) V)

/-- multiplication by `g_c - 1` -/
noncomputable def actY (V : Type v) [AddCommGroup V] [Module k V]
    [Module (MonoidAlgebra k (Ea p)) V] [IsScalarTower k (MonoidAlgebra k (Ea p)) V]
    (c : Fin 4) : V →ₗ[k] V := Algebra.lsmul k k V (yy k p c)

/-- the derivation in coordinates -/
noncomputable def actT (c : Fin 4) : V →ₗ[k] V :=
  (β.equivFun.symm.restrictScalars k).toLinearMap ∘ₗ (der k p c).compLeft (Fin n) ∘ₗ
    (β.equivFun.restrictScalars k).toLinearMap

theorem actT_actY (c c' : Fin 4) (x : V) :
    actT β c (actY (k := k) (p := p) V c' x) - actY (k := k) (p := p) V c' (actT β c x) = if c = c' then x else 0 := by
  apply β.equivFun.injective
  have e : ∀ x, β.equivFun (actT β c x) = fun i => der k p c (β.equivFun x i) := by
    intro x
    exact β.equivFun.apply_symm_apply _
  have e2 : ∀ x, β.equivFun (actY (k := k) (p := p) V c' x) = yy k p c' • β.equivFun x := by
    intro x
    exact map_smul _ _ _
  rw [map_sub, e, e2, e2, e]
  funext i
  have := der_yy k p c c' (β.equivFun x i)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [this]
  split_ifs <;> simp

theorem actY_comm (c c' : Fin 4) (x : V) :
    actY (k := k) (p := p) V c (actY (k := k) (p := p) V c' x) =
      actY (k := k) (p := p) V c' (actY (k := k) (p := p) V c x) := by
  simp only [actY, Algebra.lsmul_coe]
  rw [smul_smul, smul_smul, mul_comm]

theorem actY_pow (c : Fin 4) : (actY (k := k) (p := p) V c) ^ p = 0 := by
  rw [actY, ← map_pow, yy_pow, map_zero]

end deg

section main
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem finite_homology (C : CochainComplex (ModuleCat.{v} (MonoidAlgebra k (Ea p))) ℤ)
    (i : ℤ) [FiniteDimensional k (C.X i)] : FiniteDimensional k (C.homology i) := by
  let T := C.sc' (i - 1) i (i + 1)
  let e : C.homology i ≃ₗ[MonoidAlgebra k (Ea p)]
      (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) :=
    ((C.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).trans
      T.moduleCatHomologyIso).toLinearEquiv
  haveI : FiniteDimensional k T.X₂ := ‹FiniteDimensional k (C.X i)›
  haveI : FiniteDimensional k (LinearMap.ker T.g.hom) :=
    inferInstanceAs (FiniteDimensional k ((LinearMap.ker T.g.hom).restrictScalars k))
  haveI : FiniteDimensional k (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k
      (LinearMap.range T.moduleCatToCycles))
  exact Module.Finite.equiv (e.restrictScalars k).symm

theorem finrank_homology (C : CochainComplex (ModuleCat.{v} (MonoidAlgebra k (Ea p))) ℤ)
    (i : ℤ) [FiniteDimensional k (C.X i)] :
    finrank k (C.homology i) + finrank k (LinearMap.range ((C.d (i - 1) i).hom.restrictScalars k))
      = finrank k (LinearMap.ker ((C.d i (i + 1)).hom.restrictScalars k)) := by
  let T := C.sc' (i - 1) i (i + 1)
  let e : C.homology i ≃ₗ[MonoidAlgebra k (Ea p)]
      (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) :=
    ((C.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)).trans
      T.moduleCatHomologyIso).toLinearEquiv
  haveI : FiniteDimensional k T.X₂ := ‹FiniteDimensional k (C.X i)›
  have h1 : finrank k (C.homology i) =
      finrank k (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles) :=
    (e.restrictScalars k).finrank_eq
  have h2 : finrank k (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles)
      = finrank k (LinearMap.ker T.g.hom ⧸
        (LinearMap.range T.moduleCatToCycles).restrictScalars k) :=
    (Submodule.Quotient.restrictScalarsEquiv k _).symm.finrank_eq
  haveI : FiniteDimensional k (LinearMap.ker T.g.hom) :=
    inferInstanceAs (FiniteDimensional k ((LinearMap.ker T.g.hom).restrictScalars k))
  have h3 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range T.moduleCatToCycles).restrictScalars k)
  have h4 : finrank k ((LinearMap.range T.moduleCatToCycles).restrictScalars k)
      = finrank k (LinearMap.range ((C.d (i - 1) i).hom.restrictScalars k)) := by
    have : ((LinearMap.range T.moduleCatToCycles).restrictScalars k).map
        ((LinearMap.ker T.g.hom).subtype.restrictScalars k)
        = LinearMap.range ((C.d (i - 1) i).hom.restrictScalars k) := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨y, rfl⟩, rfl⟩
    rw [← this]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Subtype.val_injective) _))
  rw [h1, h2, ← h4]
  exact h3

/-- **Rank four, `p` odd.** Let `k` be a field of odd characteristic `p` and `E = (ℤ/p)^4`.
A bounded complex of finitely generated free `k[E]`-modules which is not acyclic has total
homology of dimension at least `16 = 2 ^ 4` over `k`. -/
theorem sixteen_le_total_homology (hp : p ≠ 2)
    (C : CochainComplex (ModuleCat.{v} (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p)))) ℤ)
    (hfree : ∀ i, Module.Free (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p))) (C.X i))
    (hfin : ∀ i, Module.Finite (MonoidAlgebra k (Multiplicative (Fin 4 → ZMod p))) (C.X i))
    (hbdd : {i | ¬ Limits.IsZero (C.X i)}.Finite)
    (hne : ∃ i, ¬ Limits.IsZero (C.homology i)) :
    16 ≤ ∑ᶠ i, finrank k (C.homology i) := by
  classical
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  set I : Finset ℤ := hbdd.toFinset with hIdef
  have hI : ∀ i, i ∉ I → Subsingleton (C.X i) := by
    intro i hi
    have : Limits.IsZero (C.X i) := by simpa [hIdef] using hi
    exact ModuleCat.isZero_iff_subsingleton.mp this
  haveI : Module.Finite k (MonoidAlgebra k (Ea p)) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Ea p) k)
  haveI hfd : ∀ i, FiniteDimensional k (C.X i) := fun i =>
    Module.Finite.trans (MonoidAlgebra k (Ea p)) (C.X i)
  let β : ∀ i, Basis (Fin (finrank (MonoidAlgebra k (Ea p)) (C.X i)))
    (MonoidAlgebra k (Ea p)) (C.X i) := fun i => Module.finBasis _ _
  let n : ℤ → ℕ := fun i => finrank (MonoidAlgebra k (Ea p)) (C.X i)
  let b : ∀ i : I, Basis (Ea p × Fin (n i)) k (C.X i) := fun i =>
    (MonoidAlgebra.basis (Ea p) k).smulTower (β i)
  let d : ∀ i j, C.X i →ₗ[k] C.X j := fun i j => (C.d i j).hom.restrictScalars k
  have d_ne : ∀ i j, i + 1 ≠ j → d i j = 0 := by
    intro i j h
    have : C.d i j = 0 := C.shape _ _ (by simpa using h)
    simp only [d, this]
    rfl
  have d_sq : ∀ i j l, d j l ∘ₗ d i j = 0 := by
    intro i j l
    refine LinearMap.ext fun x => ?_
    have := congrArg (fun f => f.hom x) (C.d_comp_d i j l)
    exact this
  let D := totD I (fun i => C.X i) d
  let Y : Fin 4 → (∀ i : I, C.X i) →ₗ[k] (∀ i : I, C.X i) := fun c =>
    LinearMap.pi fun i => actY (p := p) (C.X i) c ∘ₗ LinearMap.proj i
  let T : Fin 4 → (∀ i : I, C.X i) →ₗ[k] (∀ i : I, C.X i) := fun c =>
    LinearMap.pi fun i => actT (β i) c ∘ₗ LinearMap.proj i
  let B := Pi.basis b
  have diag : ∀ (F : ∀ i : I, C.X i →ₗ[k] C.X i) (a c : Σ i : I, Ea p × Fin (n i)),
      B.repr ((LinearMap.pi fun i => F i ∘ₗ LinearMap.proj i :
        (∀ i : I, C.X i) →ₗ[k] (∀ i : I, C.X i)) (B c)) a ≠ 0 →
      (a.1 : ℤ) = (c.1 : ℤ) := by
    intro F a c h
    by_contra hac
    apply h
    have hne : a.1 ≠ c.1 := fun h => hac (congrArg _ h)
    simp only [B, Pi.basis_repr, Pi.basis_apply, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Pi.single_eq_of_ne hne, map_zero, Finsupp.zero_apply]
  let X : FinData k p := FinData.ofLinear B (fun a => (a.1 : ℤ)) D Y T
    (totD_sq I _ d d_sq)
    (by
      intro a c h
      by_contra hac
      apply h
      simp only [B, Pi.basis_repr, Pi.basis_apply]
      rw [totD_apply, Finset.sum_eq_zero, map_zero, Finsupp.zero_apply]
      intro i _
      by_cases hi : i = c.1
      · subst hi
        rw [d_ne _ _ (fun h => hac h.symm)]; rfl
      · rw [Pi.single_eq_of_ne hi, map_zero])
    (fun i => diag _) (fun i => diag _)
    (fun c c' => LinearMap.ext fun f => funext fun i => actY_comm c c' (f i))
    (fun c => LinearMap.ext fun f => funext fun j => by
      change yy k p c • (totD I _ d f j) = totD I _ d (Y c f) j
      rw [totD_apply, totD_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => ((C.d i j).hom.map_smul (yy k p c) (f i)).symm)
    (fun c => by
      have key : ∀ (m : ℕ) (f : ∀ i : I, C.X i) (i : I),
          (Y c ^ m) f i = (actY (k := k) (p := p) (C.X i) c ^ m) (f i) := by
        intro m
        induction m with
        | zero => intro f i; rfl
        | succ m ih =>
          intro f i
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
      refine LinearMap.ext fun f => funext fun i => ?_
      rw [key, actY_pow]; rfl)
    (fun c => LinearMap.ext fun f => funext fun i => by
      have := actT_actY (β i) c c (f i)
      rw [if_pos rfl] at this
      exact this)
    (fun c c' h => LinearMap.ext fun f => funext fun i => by
      have := actT_actY (β i) c c' (f i)
      rw [if_neg h] at this
      exact sub_eq_zero.mp this)
    (by
      intro r
      rw [← Fintype.card_subtype]
      by_cases hr : r ∈ I
      · let e : {a : Σ i : I, Ea p × Fin (n i) // (a.1 : ℤ) = r} ≃ Ea p × Fin (n r) :=
          { toFun := fun a => ⟨a.1.2.1, Fin.cast (by rw [a.2]) a.1.2.2⟩
            invFun := fun x => ⟨⟨⟨r, hr⟩, x⟩, rfl⟩
            left_inv := by
              rintro ⟨⟨⟨i, hi⟩, x⟩, h⟩
              dsimp at h
              subst h
              rfl
            right_inv := fun x => rfl }
        rw [Fintype.card_congr e, Fintype.card_prod]
        refine Dvd.intro (Fintype.card (Fin (n r))) ?_
        congr 1
        simp [Ea, ZMod.card]
      · haveI : IsEmpty {a : Σ i : I, Ea p × Fin (n i) // (a.1 : ℤ) = r} :=
          ⟨fun a => hr (a.2 ▸ a.1.1.2)⟩
        rw [Fintype.card_eq_zero]
        exact dvd_zero _)
  have hX : X.h + finrank k (LinearMap.range D) = finrank k (LinearMap.ker D) :=
    FinData.ofLinear_h B _ D Y T _ _ _ _ _ _ _ _ _ _
  have hz : ∀ i, i ∉ I → finrank k (C.homology i) = 0 := by
    intro i hi
    have := finrank_homology C i
    haveI := hI i hi
    have h0 : finrank k (LinearMap.ker ((C.d i (i + 1)).hom.restrictScalars k)) = 0 :=
      finrank_zero_of_subsingleton
    omega
  have hs : ∑ᶠ i, finrank k (C.homology i) = ∑ i ∈ I, finrank k (C.homology i) :=
    finsum_eq_sum_of_support_subset _ fun i hi => by by_contra h; exact hi (hz i h)
  have hsum : ∑ i ∈ I, finrank k (C.homology i) + finrank k (LinearMap.range D)
      = finrank k (LinearMap.ker D) := by
    rw [totD_finrank_ker I _ d d_ne hI, totD_finrank_range' I _ d d_ne hI,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => finrank_homology C i
  have hXs : X.h = ∑ᶠ i, finrank k (C.homology i) := by rw [hs]; omega
  rw [← hXs]
  refine finData_bound hp3 X ?_
  rw [hXs, hs]
  obtain ⟨i, hi⟩ := hne
  intro h0
  haveI : FiniteDimensional k (C.homology i) := finite_homology C i
  have hiz : finrank k (C.homology i) = 0 := by
    by_cases h : i ∈ I
    · exact (Finset.sum_eq_zero_iff.mp h0) i h
    · exact hz i h
  exact hi (ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hiz))

end main

end CarlssonFour
