module

public import CarlssonFour.Homol
public import CarlssonFour.ReflMod

@[expose] public section

/-! The homological algebra of Section 5 over a factorial noetherian domain. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.all false

variable {R : Type u} [CommRing R] {I : Ideal R}

theorem Dep.monoF {k l : ℕ} (h : k ≤ l) {M : Type u} [AddCommGroup M] [Module R M]
    (hM : Dep I l M) : Dep I k M := fun L _ _ _ hL i hi => hM L hL i (by omega)

theorem Refl.equiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : Refl R M) : Refl R N := by
  intro n g w hg hw
  obtain ⟨x, hx⟩ := hM n g (fun i => e.symm (w i)) hg (fun i j => by
    rw [← map_smul, ← map_smul, hw])
  exact ⟨e x, fun i => by rw [← map_smul, ← hx, e.apply_symm_apply]⟩

theorem refl_botF (M : Type u) [AddCommGroup M] [Module R M] :
    Refl R (⊥ : Submodule R M) :=
  fun _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩

/-- vectors mapped into the line of the first basis vector -/
def NN (A : Matrix (Fin 14) (Fin 14) R) : Submodule R (Fin 14 → R) :=
  LinearMap.ker (LinearMap.pi fun i : {i : Fin 14 // i ≠ 0} =>
    (LinearMap.proj i.1 : (Fin 14 → R) →ₗ[R] R) ∘ₗ A.mulVecLin)

theorem mem_NN {A : Matrix (Fin 14) (Fin 14) R} {x : Fin 14 → R} :
    x ∈ NN A ↔ ∀ i, i ≠ 0 → (A *ᵥ x) i = 0 := by
  unfold NN
  rw [LinearMap.mem_ker, funext_iff]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

/-- the coefficient -/
def al (A : Matrix (Fin 14) (Fin 14) R) : NN A →ₗ[R] R :=
  (LinearMap.proj 0 : (Fin 14 → R) →ₗ[R] R) ∘ₗ A.mulVecLin ∘ₗ (NN A).subtype

theorem al_spec {A : Matrix (Fin 14) (Fin 14) R} (x : NN A) :
    A *ᵥ (x : Fin 14 → R) = al A x • (Pi.single 0 1 : Fin 14 → R) := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [al]
  · rw [mem_NN.1 x.2 i hi]; simp [Pi.single_eq_of_ne hi]

theorem al_eq {A : Matrix (Fin 14) (Fin 14) R} (x : NN A) :
    al A x = (A *ᵥ (x : Fin 14 → R)) 0 := rfl

theorem mem_ker_al {A : Matrix (Fin 14) (Fin 14) R} (x : NN A) :
    x ∈ LinearMap.ker (al A) ↔ A *ᵥ (x : Fin 14 → R) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h; rw [al_spec, h, zero_smul]
  · intro h; rw [al_eq, h]; rfl

theorem mul_zero_vec {A B : Matrix (Fin 14) (Fin 14) R} (h : A * B = 0) (x : Fin 14 → R) :
    A *ᵥ (B *ᵥ x) = 0 := by rw [mulVec_mulVec, h, zero_mulVec]

/-- `B` as a map into `NN A` -/
def Bto (A B : Matrix (Fin 14) (Fin 14) R) (h : A * B = 0) : (Fin 14 → R) →ₗ[R] NN A :=
  B.mulVecLin.codRestrict _ fun x => mem_NN.2 fun i _ => by
    rw [mulVecLin_apply, mul_zero_vec h]; rfl

theorem Bto_coe (A B : Matrix (Fin 14) (Fin 14) R) (h : A * B = 0) (x : Fin 14 → R) :
    (Bto A B h x : Fin 14 → R) = B *ᵥ x := rfl

theorem al_Bto (A B : Matrix (Fin 14) (Fin 14) R) (h : A * B = 0) (x : Fin 14 → R) :
    al A (Bto A B h x) = 0 := by rw [al_eq, Bto_coe, mul_zero_vec h]; rfl

/-- one half of the torsion hypothesis -/
def Null (I : Ideal R) (A B : Matrix (Fin 14) (Fin 14) R) : Prop :=
  ∃ N : ℕ, ∀ r ∈ I ^ N, ∃ G G' : Matrix (Fin 14) (Fin 14) R, A * G + G' * B = r • 1

theorem Null.vec {A B G G' : Matrix (Fin 14) (Fin 14) R} {r : R} (h : A * G + G' * B = r • 1)
    {x : Fin 14 → R} (hx : B *ᵥ x = 0) : r • x = A *ᵥ (G *ᵥ x) := by
  have := congrArg (· *ᵥ x) h
  simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, smul_mulVec, one_mulVec]
    at this
  exact this.symm

section
variable [IsDomain R]

theorem exists_ne_pow (hI : I ≠ ⊥) (N : ℕ) : ∃ r ∈ I ^ N, r ≠ 0 := by
  have : I ^ N ≠ ⊥ := pow_ne_zero N hI
  exact Submodule.exists_mem_ne_zero_of_ne_bot this

/-- `im A ⊆ ker B` -/
def incAB (A B : Matrix (Fin 14) (Fin 14) R) (h : B * A = 0) :
    LinearMap.range A.mulVecLin →ₗ[R] LinearMap.ker B.mulVecLin :=
  Submodule.inclusion (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mul_zero_vec h])

theorem incAB_tors {A B : Matrix (Fin 14) (Fin 14) R} (h : B * A = 0) (hn : Null I A B) :
    Tors I (LinearMap.ker B.mulVecLin ⧸ LinearMap.range (incAB A B h)) := by
  obtain ⟨N, hN⟩ := hn
  refine ⟨N, fun r hr x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨G, G', hG⟩ := hN r hr
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨A *ᵥ (G *ᵥ (x : Fin 14 → R)), ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
  exact (Null.vec hG x.2).symm

variable [IsNoetherianRing R]

/-- Existence of the map `Y`. -/
theorem existsY (hI : I ≠ ⊥) (hD : Dep I 4 R) (A B : Matrix (Fin 14) (Fin 14) R)
    (hAB : A * B = 0) (hBA : B * A = 0) (h1 : Null I A B) (h2 : Null I B A)
    (hB0 : B *ᵥ (Pi.single 0 1) = 0)
    (T : (Fin 2 → R) →ₗ[R] (Fin 5 → R)) (hT : Function.Injective T)
    (y : (Fin 14 → R) →ₗ[R] (Fin 5 → R)) (hy : ∀ x, y (A *ᵥ x) ∈ LinearMap.range T) :
    Dep I 3 ((Fin 5 → R) ⧸ LinearMap.range T) ∧
    ∃ Y : NN A →ₗ[R] ((Fin 5 → R) ⧸ LinearMap.range T),
      ∀ q, Y (Bto A B hAB q) = (LinearMap.range T).mkQ (y q) := by
  have hC : Dep I 3 ((Fin 5 → R) ⧸ LinearMap.range T) :=
    Dep.quot (k := 3) T (LinearMap.range T).mkQ hT (Submodule.mkQ_surjective _)
      (Submodule.ker_mkQ _).symm (hD.free _) ((hD.monoF (by omega)).free _)
  refine ⟨hC, ?_⟩
  -- `u` on the image of `A`
  let u : LinearMap.range A.mulVecLin →ₗ[R] (Fin 2 → R) :=
    (LinearEquiv.ofInjective T hT).symm.toLinearMap ∘ₗ
      (y ∘ₗ (LinearMap.range A.mulVecLin).subtype).codRestrict (LinearMap.range T) (by
        rintro ⟨_, x, rfl⟩; exact hy x)
  have hu : ∀ x, T (u x) = y x := fun x => LinearEquiv.ofInjective_symm_apply (h := hT) T _
  obtain ⟨g, hg⟩ := Dep.extend_two (I := I) ((hD.monoF (by omega : 2 ≤ 4)).free (Fin 2 → R))
    (incAB A B hBA) (Submodule.inclusion_injective _) (incAB_tors hBA h1) u
  have hgy : ∀ x : LinearMap.ker B.mulVecLin, T (g x) = y x := by
    intro x
    obtain ⟨N, hN⟩ := h1
    obtain ⟨r, hr, hr0⟩ := exists_ne_pow hI N
    obtain ⟨G, G', hG⟩ := hN r hr
    have e1 := Null.vec hG x.2
    apply smul_right_injective (Fin 5 → R) hr0
    simp only
    rw [← map_smul, ← map_smul, ← map_smul, e1]
    have e2 : r • x = incAB A B hBA ⟨A *ᵥ (G *ᵥ (x : Fin 14 → R)), ⟨_, rfl⟩⟩ := Subtype.ext e1
    rw [e2]
    exact (congrArg T (LinearMap.congr_fun hg _)).trans (hu _)
  -- the map on the image of `B`
  have hk : LinearMap.ker B.mulVecLin ≤ LinearMap.ker ((LinearMap.range T).mkQ ∘ₗ y) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨g ⟨x, hx⟩, hgy ⟨x, hx⟩⟩
  let w : LinearMap.range B.mulVecLin →ₗ[R] ((Fin 5 → R) ⧸ LinearMap.range T) :=
    (LinearMap.ker B.mulVecLin).liftQ _ hk ∘ₗ B.mulVecLin.quotKerEquivRange.symm.toLinearMap
  have hw : ∀ q, w ⟨B.mulVecLin q, LinearMap.mem_range_self _ q⟩ = (LinearMap.range T).mkQ (y q) := by
    intro q
    exact congrArg ((LinearMap.ker B.mulVecLin).liftQ _ hk)
      (LinearMap.quotKerEquivRange_symm_apply_image B.mulVecLin q (LinearMap.mem_range_self _ q))
  obtain ⟨g1, hg1⟩ := Dep.extend_two (I := I) (hC.monoF (by omega : 2 ≤ 3))
    (incAB B A hAB) (Submodule.inclusion_injective _) (incAB_tors hAB h2) w
  let j : LinearMap.ker A.mulVecLin →ₗ[R] NN A := Submodule.inclusion fun x hx =>
    mem_NN.2 fun i _ => by
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx; rw [hx]; rfl
  obtain ⟨Y, hY⟩ := Dep.extend_three hC (U := R) j (Submodule.inclusion_injective _) (al A)
    (by
      ext x
      rw [mem_ker_al]
      constructor
      · rintro ⟨z, rfl⟩; exact z.2
      · intro h; exact ⟨⟨x, h⟩, rfl⟩)
    (by
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun r hr x => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨G, G', hG⟩ := hN r hr
      have e1 := Null.vec hG hB0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hm : G *ᵥ (Pi.single 0 1) ∈ NN A := mem_NN.2 fun i hi => by
        rw [← e1]; simp [Pi.single_eq_of_ne hi]
      refine ⟨x • ⟨_, hm⟩, ?_⟩
      rw [map_smul, al_eq]
      simp only
      rw [← e1]; simp [mul_comm]) g1
  refine ⟨Y, fun q => ?_⟩
  rw [← hw, ← hg1, ← hY]
  rfl

variable [UniqueFactorizationMonoid R]

theorem refl_NN (hR : ¬ IsField R) (A : Matrix (Fin 14) (Fin 14) R) : Refl R (NN A) :=
  Refl.comap hR (refl_pi hR _) _ ⊥ (refl_botF _)

/-- The kernel of `Y` is generated by the split part and one more element. -/
theorem coreE (hR : ¬ IsField R) (hD : Dep I 4 R) {N : Type u} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.IsTorsionFree R N] (hN : Refl R N)
    (hrk : Module.finrank R N ≤ 8)
    (T : (Fin 2 → R) →ₗ[R] (Fin 5 → R)) (hT : Function.Injective T)
    (hC : Dep I 3 ((Fin 5 → R) ⧸ LinearMap.range T))
    (Y : N →ₗ[R] ((Fin 5 → R) ⧸ LinearMap.range T)) (hYs : Function.Surjective Y)
    (σ : (Fin 4 → R) →ₗ[R] N) (ρ : N →ₗ[R] (Fin 4 → R))
    (hρ : ∀ s, ρ (σ s) = s) (hσ : ∀ s, Y (σ s) = 0) :
    Dep I 3 N ∧ ∃ d : N, ∀ x, Y x = 0 → ∃ (c : R) (s : Fin 4 → R), x = σ s + c • d := by
  let F : N →ₗ[R] ((Fin 5 → R) ⧸ LinearMap.range T) × (Fin 4 → R) := Y.prod ρ
  have hF : Function.Surjective F := by
    rintro ⟨c, s⟩
    obtain ⟨n, rfl⟩ := hYs c
    refine ⟨n + σ (s - ρ n), Prod.ext ?_ ?_⟩
    · change Y (n + σ (s - ρ n)) = Y n
      rw [map_add, hσ, add_zero]
    · change ρ (n + σ (s - ρ n)) = s
      rw [map_add, hρ]; abel
  have hFm : ∀ x, x ∈ LinearMap.ker F ↔ Y x = 0 ∧ ρ x = 0 := fun x => by
    rw [LinearMap.mem_ker]; exact Prod.ext_iff
  have hE : Refl R (LinearMap.ker F) := by
    intro n g w hg hw
    obtain ⟨x, hx⟩ := hN n g (fun i => (w i : N)) hg
      (fun i j => congrArg Subtype.val (hw i j))
    have hgn : ∃ i, g i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact not_isUnit_zero (hg 0 fun i => by rw [hc i])
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (Y x)
    have hm : ∀ i, g i • z ∈ LinearMap.range T := fun i => by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, hz, ← map_smul,
        ← hx]
      exact ((hFm _).1 (w i).2).1
    obtain ⟨z', hz'⟩ := (Refl.equiv (LinearEquiv.ofInjective T hT) (refl_pi hR (Fin 2))) n g
      (fun i => ⟨g i • z, hm i⟩) hg (fun i j => Subtype.ext (by
        simp only [Submodule.coe_smul]; rw [smul_comm]))
    obtain ⟨i, hi⟩ := hgn
    have e : z = z' := smul_right_injective (Fin 5 → R) hi (congrArg Subtype.val (hz' i))
    have hxE : x ∈ LinearMap.ker F := by
      rw [hFm]
      constructor
      · rw [← hz, e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact z'.2
      · apply smul_right_injective (Fin 4 → R) hi
        simp only
        rw [← map_smul, ← hx, smul_zero]
        exact ((hFm _).1 (w i).2).2
    exact ⟨⟨x, hxE⟩, fun i => Subtype.ext (hx i)⟩
  have r2 : Module.finrank R ((Fin 5 → R) ⧸ LinearMap.range T) = 3 := by
    have e1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
    rw [LinearMap.finrank_range_of_inj hT] at e1
    simp only [Module.finrank_fin_fun] at e1
    omega
  have dC : Dep I 3 (((Fin 5 → R) ⧸ LinearMap.range T) × (Fin 4 → R)) :=
    Dep.mid (LinearMap.inr R _ _) (LinearMap.fst R _ _) LinearMap.inr_injective
      LinearMap.fst_surjective (LinearMap.range_inr R _ _)
      ((hD.monoF (by omega)).free _) hC
  have r3 : Module.finrank R (((Fin 5 → R) ⧸ LinearMap.range T) × (Fin 4 → R)) = 7 := by
    have e1 := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.fst R ((Fin 5 → R) ⧸ LinearMap.range T) (Fin 4 → R))
    rw [LinearMap.range_eq_top.2 LinearMap.fst_surjective, finrank_top, r2, LinearMap.ker_fst,
      LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun] at e1
    omega
  have r4 : Module.finrank R (LinearMap.ker F) ≤ 1 := by
    have e1 := LinearMap.finrank_range_add_finrank_ker F
    rw [LinearMap.range_eq_top.2 hF, finrank_top, r3] at e1
    omega
  have hfree : Module.Free R (LinearMap.ker F) := Refl.free_of_rank_le_one hR hE r4
  obtain ⟨d, hd⟩ := finrank_le_one_iff.1 r4
  refine ⟨Dep.mid (LinearMap.ker F).subtype F (Submodule.injective_subtype _) hF
    (by rw [Submodule.range_subtype]) ((hD.monoF (by omega)).free _) dC, d, fun x hx => ?_⟩
  have hm : x - σ (ρ x) ∈ LinearMap.ker F := by
    rw [hFm, map_sub, map_sub, hσ, hρ, hx, sub_self, sub_self]; exact ⟨rfl, rfl⟩
  obtain ⟨c, hc⟩ := hd ⟨_, hm⟩
  have hc' : c • (d : N) = x - σ (ρ x) := congrArg Subtype.val hc
  exact ⟨c, ρ x, by rw [hc']; abel⟩

theorem finrank_NN (A : Matrix (Fin 14) (Fin 14) R)
    (hrk : Module.finrank R (LinearMap.ker A.mulVecLin) = 7) : Module.finrank R (NN A) ≤ 8 := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (al A)
  have e2 : Module.finrank R (LinearMap.range (al A)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (al A))
    rwa [Module.finrank_self] at this
  have e3 : Module.finrank R (LinearMap.ker (al A)) ≤ 7 := by
    rw [← hrk]
    let j : LinearMap.ker (al A) →ₗ[R] LinearMap.ker A.mulVecLin :=
      ((NN A).subtype ∘ₗ (LinearMap.ker (al A)).subtype).codRestrict _
        fun x => (mem_ker_al x.1).1 x.2
    refine LinearMap.finrank_le_finrank_of_injective (f := j) fun a b h => ?_
    have h' : ((a : NN A) : Fin 14 → R) = ((b : NN A) : Fin 14 → R) :=
      congrArg (fun z : LinearMap.ker A.mulVecLin => (z : Fin 14 → R)) h
    exact Subtype.ext (Subtype.ext h')
  omega

/-- The conclusion from `Y`. -/
theorem core (hR : ¬ IsField R) (hI : I ≠ ⊥) (hD : Dep I 4 R) (A B : Matrix (Fin 14) (Fin 14) R)
    (hAB : A * B = 0) (hBA : B * A = 0) (h1 : Null I A B)
    (hB0 : B *ᵥ (Pi.single 0 1) = 0)
    (hrk : Module.finrank R (LinearMap.ker A.mulVecLin) = 7)
    (T : (Fin 2 → R) →ₗ[R] (Fin 5 → R)) (hT : Function.Injective T)
    (hC : Dep I 3 ((Fin 5 → R) ⧸ LinearMap.range T))
    (y : (Fin 14 → R) →ₗ[R] (Fin 5 → R)) (hy : Function.Surjective y)
    (Y : NN A →ₗ[R] ((Fin 5 → R) ⧸ LinearMap.range T))
    (hY : ∀ q, Y (Bto A B hAB q) = (LinearMap.range T).mkQ (y q))
    (σ : (Fin 4 → R) →ₗ[R] NN A) (ρ : (Fin 14 → R) →ₗ[R] (Fin 4 → R))
    (hρ : ∀ s, ρ (σ s) = s) (hσ : ∀ s, Y (σ s) = 0) (h0 : al A (σ (Pi.single 0 1)) = 0) :
    (∃ f : Fin 4 → R, ∀ a : R,
      a • (Pi.single 0 1 : Fin 14 → R) ∈ LinearMap.range A.mulVecLin ↔
        a ∈ Ideal.span (Set.range f)) ∧
    LinearMap.ker B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ Submodule.span R {Pi.single 0 1} := by
  have hYs : Function.Surjective Y := by
    intro z
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨q, rfl⟩ := hy z
    exact ⟨_, hY q⟩
  obtain ⟨dN, d, hd⟩ := coreE hR hD (refl_NN hR A) (finrank_NN A hrk) T hT hC Y hYs σ
    (ρ ∘ₗ (NN A).subtype) hρ hσ
  constructor
  · refine ⟨![al A (σ (Pi.single 1 1)), al A (σ (Pi.single 2 1)), al A (σ (Pi.single 3 1)),
      al A d], fun a => ?_⟩
    have key : ∀ c, c ∈ Ideal.span (Set.range
        ![al A (σ (Pi.single 1 1)), al A (σ (Pi.single 2 1)), al A (σ (Pi.single 3 1)),
          al A d]) ↔ ∃ x : NN A, al A x = c := by
      intro c
      constructor
      · intro hc
        have : Ideal.span (Set.range
          ![al A (σ (Pi.single 1 1)), al A (σ (Pi.single 2 1)), al A (σ (Pi.single 3 1)),
            al A d]) ≤ LinearMap.range (al A) := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> exact ⟨_, rfl⟩
        exact this hc
      · rintro ⟨x, rfl⟩
        obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (Y x)
        obtain ⟨q, rfl⟩ := hy z
        have hxE : Y (x - Bto A B hAB q) = 0 := by rw [map_sub, hY, hz, sub_self]
        have e1 : al A x = al A (x - Bto A B hAB q) := by rw [map_sub, al_Bto, sub_zero]
        rw [e1]
        obtain ⟨c, s, e2⟩ := hd _ hxE
        have e3 : s = ∑ i, s i • (Pi.single i 1 : Fin 4 → R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [e2, map_add, e3, map_sum, map_sum, map_smul]
        simp only [map_smul]
        rw [Fin.sum_univ_four, h0, smul_zero, zero_add]
        have hi : ∀ i, ![al A (σ (Pi.single 1 1)), al A (σ (Pi.single 2 1)),
            al A (σ (Pi.single 3 1)), al A d] i ∈ Ideal.span (Set.range
          ![al A (σ (Pi.single 1 1)), al A (σ (Pi.single 2 1)), al A (σ (Pi.single 3 1)),
            al A d]) := fun i => Ideal.subset_span ⟨i, rfl⟩
        exact add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ (hi 0))
          (Ideal.mul_mem_left _ _ (hi 1))) (Ideal.mul_mem_left _ _ (hi 2)))
          (Ideal.mul_mem_left _ _ (hi 3))
    rw [key]
    constructor
    · rintro ⟨x, hx⟩
      rw [mulVecLin_apply] at hx
      refine ⟨⟨x, mem_NN.2 fun i hi => by rw [hx]; simp [Pi.single_eq_of_ne hi]⟩, ?_⟩
      rw [al_eq]; simp only; rw [hx]; simp
    · rintro ⟨x, rfl⟩
      exact ⟨x, al_spec x⟩
  · let P := LinearMap.ker B.mulVecLin
    let ff : ((Fin 14 → R) × R) →ₗ[R] P :=
      ((A.mulVecLin ∘ₗ LinearMap.fst R _ _) -
        (LinearMap.toSpanSingleton R (Fin 14 → R) (Pi.single 0 1)) ∘ₗ LinearMap.snd R _ _).codRestrict
        _ (fun x => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          simp only [LinearMap.comp_apply, mulVecLin_apply, LinearMap.toSpanSingleton_apply]
          rw [mul_zero_vec hBA, mulVec_smul, hB0]; simp)
    have hff : ∀ x, (ff x : Fin 14 → R) = A *ᵥ x.1 - x.2 • Pi.single 0 1 := fun x => rfl
    have dG : Dep I 2 (LinearMap.range ff) := by
      refine Dep.quot (k := 2) ((NN A).subtype.prod (al A)) ff.rangeRestrict
        (fun a b h => Subtype.ext (congrArg Prod.fst h)) ff.surjective_rangeRestrict ?_ dN
        ((hD.monoF (by omega)).free _)
      rw [LinearMap.ker_rangeRestrict]
      ext ⟨x, a⟩
      rw [LinearMap.mem_ker]
      constructor
      · rintro ⟨z, hz⟩
        have hz1 : (z : Fin 14 → R) = x := congrArg Prod.fst hz
        have hz2 : al A z = a := congrArg Prod.snd hz
        apply Subtype.ext
        rw [hff]
        simp only
        rw [← hz1, ← hz2, al_spec, sub_self]; rfl
      · intro h
        have h' := congrArg Subtype.val h
        rw [hff] at h'
        have h'' : A *ᵥ x = a • Pi.single 0 1 := sub_eq_zero.1 h'
        refine ⟨⟨x, mem_NN.2 fun i hi => by rw [h'']; simp [Pi.single_eq_of_ne hi]⟩, ?_⟩
        refine Prod.ext rfl ?_
        change al A _ = a
        rw [al_eq]; simp only; rw [h'']; simp
    have htop : LinearMap.range ff = ⊤ := by
      refine Dep.eq_top hI _ dG ?_
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun r hr x => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨G, G', hG⟩ := hN r hr
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨(G *ᵥ (x : Fin 14 → R), 0), Subtype.ext ?_⟩
      rw [hff, zero_smul, sub_zero]
      exact (Null.vec hG x.2).symm
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨a, b⟩, hab⟩ := (LinearMap.range_eq_top.1 htop) ⟨x, hx⟩
      have hx' := congrArg Subtype.val hab
      rw [hff] at hx'
      simp only at hx'
      rw [← hx']
      exact sub_mem (Submodule.mem_sup_left ⟨a, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
      refine ⟨?_, hB0⟩
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mul_zero_vec hBA]

end

end CarlssonFour
