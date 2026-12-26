module

public import CarlssonFour.FourGenGr
public import CarlssonFour.FourGenAlg

@[expose] public section

/-! The graded part of Section 5. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.all false

section
variable {R : Type u} [CommRing R] [IsDomain R]

/-- Saturated submodules inherit the property. -/
theorem Refl.sat {M : Type u} [AddCommGroup M] [Module R M] (hM : Refl R M) (U : Submodule R M)
    (hU : ∀ (r : R) (x : M), r ≠ 0 → r • x ∈ U → x ∈ U) : Refl R U := by
  intro n g w hg hw
  obtain ⟨x, hx⟩ := hM n g (fun i => (w i : M)) hg (fun i j => congrArg Subtype.val (hw i j))
  have hgn : ∃ i, g i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact not_isUnit_zero (hg 0 fun i => by rw [hc i])
  obtain ⟨i, hi⟩ := hgn
  exact ⟨⟨x, hU _ x hi (by rw [← hx]; exact (w i).2)⟩, fun i => Subtype.ext (hx i)⟩

/-- last five coordinates -/
def y5 : (Fin 14 → R) →ₗ[R] (Fin 5 → R) where
  toFun x l := x (Fin.natAdd 9 l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem y5_apply (x : Fin 14 → R) (l : Fin 5) : y5 x l = x (Fin.natAdd 9 l) := rfl

theorem y5_surj : Function.Surjective (y5 (R := R)) := fun z =>
  ⟨fun i => if h : 9 ≤ (i : ℕ) then z ⟨i - 9, by omega⟩ else 0, by
    ext l
    rw [y5_apply]
    have : 9 ≤ ((Fin.natAdd 9 l : Fin 14) : ℕ) := by simp
    rw [dif_pos this]
    congr 1
    ext; simp⟩

/-- saturation of the first thirteen columns of the last five rows -/
def W1 (A : Matrix (Fin 14) (Fin 14) R) : Submodule R (Fin 5 → R) where
  carrier := {z | z 3 = 0 ∧ z 4 = 0 ∧ ∀ l l' : Fin 5, l < 3 → l' < 3 → ∀ c : Fin 14, c ≤ 12 →
    A (Fin.natAdd 9 l') c * z l = A (Fin.natAdd 9 l) c * z l'}
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨by simp [h1, h1'], by simp [h2, h2'], fun l l' hl hl' c hc => ?_⟩
    simp only [Pi.add_apply, mul_add, h3 l l' hl hl' c hc, h3' l l' hl hl' c hc]
  zero_mem' := ⟨rfl, rfl, fun _ _ _ _ _ _ => by simp⟩
  smul_mem' := by
    rintro r a ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], by simp [h2], fun l l' hl hl' c hc => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination r * h3 l l' hl hl' c hc

theorem mem_W1 {A : Matrix (Fin 14) (Fin 14) R} {z : Fin 5 → R} : z ∈ W1 A ↔
    z 3 = 0 ∧ z 4 = 0 ∧ ∀ l l' : Fin 5, l < 3 → l' < 3 → ∀ c : Fin 14, c ≤ 12 →
    A (Fin.natAdd 9 l') c * z l = A (Fin.natAdd 9 l) c * z l' := Iff.rfl

variable [IsNoetherianRing R] [UniqueFactorizationMonoid R]

/-- The factorisation of the last five rows, as an injective map with controlled image. -/
theorem existsT (hR : ¬ IsField R) (A : Matrix (Fin 14) (Fin 14) R)
    (upA : ∀ i j, j ≤ i → A i j = 0) (corner : A 12 13 ≠ 0)
    (minors : ∀ i i' j j' : Fin 14, 9 ≤ i → 9 ≤ i' → i ≤ 11 → i' ≤ 11 → j ≤ 12 → j' ≤ 12 →
      A i j * A i' j' = A i j' * A i' j)
    (nonzero : ∃ i j : Fin 14, 9 ≤ i ∧ i ≤ 11 ∧ j ≤ 12 ∧ A i j ≠ 0) :
    ∃ T : (Fin 2 → R) →ₗ[R] (Fin 5 → R), Function.Injective T ∧
      (∀ x, y5 (A *ᵥ x) ∈ LinearMap.range T) ∧
      ∀ z, z ∈ LinearMap.range T ↔ ∃ (s : R), ∃ w ∈ W1 A, z = s • y5 (fun i => A i 13) + w := by
  have hcol : ∀ c : Fin 14, c ≤ 12 → y5 (fun i => A i c) ∈ W1 A := by
    intro c hc
    refine ⟨upA _ _ (hc.trans (by decide)), upA _ _ (hc.trans (by decide)),
      fun l l' hl hl' c' hc' => ?_⟩
    simp only [y5_apply]
    have a1 : ∀ l : Fin 5, l < 3 → 9 ≤ (Fin.natAdd 9 l : Fin 14) ∧
      (Fin.natAdd 9 l : Fin 14) ≤ 11 := by decide
    rw [mul_comm (A (Fin.natAdd 9 l) c')]
    exact minors _ _ _ _ (a1 l' hl').1 (a1 l hl).1 (a1 l' hl').2 (a1 l hl).2 hc' hc |>.trans rfl
  obtain ⟨i0, c0, h9, h11, hc0, hne⟩ := nonzero
  obtain ⟨l0, hl0, rfl⟩ : ∃ l0 : Fin 5, l0 < 3 ∧ i0 = Fin.natAdd 9 l0 := by
    clear * - h9 h11
    revert i0; decide
  have hW : Refl R (W1 A) := by
    refine Refl.sat (refl_pi hR _) _ fun r z hr hz => ?_
    obtain ⟨h1, h2, h3⟩ := hz
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    refine ⟨(mul_eq_zero.1 h1).resolve_left hr, (mul_eq_zero.1 h2).resolve_left hr,
      fun l l' hl hl' c hc => mul_left_cancel₀ hr ?_⟩
    linear_combination h3 l l' hl hl' c hc
  have hr : Module.finrank R (W1 A) ≤ 1 := by
    rw [← Module.finrank_self R]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.proj l0 : (Fin 5 → R) →ₗ[R] R) ∘ₗ (W1 A).subtype) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, h1, h2, h3⟩ hz
    have hz' : z l0 = 0 := hz
    have h4 : ∀ l : Fin 5, l < 3 → z l = 0 := fun l hl => by
      have := h3 l l0 hl hl0 c0 hc0
      rw [hz', mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hne
    apply Subtype.ext
    funext l
    fin_cases l
    · exact h4 0 (by decide)
    · exact h4 1 (by decide)
    · exact h4 2 (by decide)
    · exact h1
    · exact h2
  have hfree : Module.Free R (W1 A) := Refl.free_of_rank_le_one hR hW hr
  obtain ⟨g, hg⟩ := finrank_le_one_iff.1 hr
  have hg0 : (g : Fin 5 → R) ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hg ⟨_, hcol c0 hc0⟩
    have h1 := congrFun (congrArg Subtype.val hc) l0
    rw [Submodule.coe_smul, h, smul_zero] at h1
    exact hne h1.symm
  let T : (Fin 2 → R) →ₗ[R] (Fin 5 → R) :=
    LinearMap.toSpanSingleton R _ (y5 fun i => A i 13) ∘ₗ (LinearMap.proj 0) +
      LinearMap.toSpanSingleton R _ (g : Fin 5 → R) ∘ₗ (LinearMap.proj 1)
  have hT : ∀ s, T s = s 0 • (y5 fun i => A i 13) + s 1 • (g : Fin 5 → R) := fun s => rfl
  have hr : ∀ z, z ∈ LinearMap.range T ↔
      ∃ (s : R), ∃ w ∈ W1 A, z = s • y5 (fun i => A i 13) + w := by
    intro z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s 0, _, (W1 A).smul_mem (s 1) g.2, hT s⟩
    · rintro ⟨s, w, hw, rfl⟩
      obtain ⟨c, hc⟩ := hg ⟨w, hw⟩
      refine ⟨![s, c], ?_⟩
      rw [hT]
      have := congrArg Subtype.val hc
      simp only [Submodule.coe_smul] at this
      simp [this]
  refine ⟨T, ?_, fun x => ?_, hr⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    rw [hT] at hs
    have h1 := congrFun hs 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g.2.1, mul_zero, add_zero] at h1
    have h2 : s 0 = 0 := (mul_eq_zero.1 h1).resolve_right corner
    rw [h2, zero_smul, zero_add] at hs
    have h3 : s 1 = 0 := (smul_eq_zero.1 hs).resolve_right hg0
    funext i
    fin_cases i
    · exact h2
    · exact h3
  · have e : A *ᵥ x = ∑ c, x c • fun i => A i c := by
      ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [hr]
    by_cases hc : c ≤ 12
    · exact ⟨0, _, hcol c hc, by simp⟩
    · have : c = 13 := by clear * - hc; revert c; decide
      subst this
      exact ⟨1, 0, zero_mem _, by simp⟩

end

variable {K : Type u} [Field K]

theorem W1_graded (A : Matrix (Fin 14) (Fin 14) (S K)) (w0 w1 : Fin 14 → ℤ) (p : ℤ)
    (hA : ∀ a b, IsHomZ (A a b) (w0 b - (w1 a - p))) (d : ℤ) (z : Fin 5 → S K) (hz : z ∈ W1 A) :
    (Gr.pi fun l : Fin 5 => w1 (Fin.natAdd 9 l)).π d z ∈ W1 A := by
  obtain ⟨h1, h2, h3⟩ := hz
  have h0 : ∀ e, hc e (0 : S K) = 0 := fun e => by
    have := hc_add e (0 : S K) 0; simpa using this
  refine ⟨?_, ?_, fun l l' hl hl' c hc => ?_⟩
  · rw [Gr.pi_apply, h1, h0]
  · rw [Gr.pi_apply, h2, h0]
  · rw [Gr.pi_apply, Gr.pi_apply]
    have e1 := hc_mul (hA (Fin.natAdd 9 l') c)
      (d - w1 (Fin.natAdd 9 l) - w1 (Fin.natAdd 9 l') + w0 c + p) (z l)
    have e2 := hc_mul (hA (Fin.natAdd 9 l) c)
      (d - w1 (Fin.natAdd 9 l) - w1 (Fin.natAdd 9 l') + w0 c + p) (z l')
    rw [h3 l l' hl hl' c hc, e2] at e1
    rw [show d - w1 (Fin.natAdd 9 l) = d - w1 (Fin.natAdd 9 l) - w1 (Fin.natAdd 9 l') + w0 c + p -
      (w0 c - (w1 (Fin.natAdd 9 l') - p)) by ring, ← e1]
    congr 2; ring

/-- Section 5 with all data on `Fin 14`. -/
theorem main14 (A B : Matrix (Fin 14) (Fin 14) (S K)) (w0 w1 : Fin 14 → ℤ) (p : ℤ)
    (hA : ∀ a b, IsHomZ (A a b) (w0 b - (w1 a - p)))
    (hB : ∀ a b, IsHomZ (B a b) (w1 b - w0 a))
    (lt : ∀ j l, j ≤ l → w0 j < w1 l)
    (hAB : A * B = 0) (hBA : B * A = 0) (n1 : Null (mm K) A B) (n2 : Null (mm K) B A)
    (hrk : Module.finrank (S K) (LinearMap.ker A.mulVecLin) = 7)
    (upA : ∀ i j, j ≤ i → A i j = 0) (upB : ∀ i j, j ≤ i → B i j = 0)
    (col1 : ∀ i, i ≠ 0 → A i 1 = 0) (col2 : ∀ i, i ≠ 0 → A i 2 = 0) (corner : A 12 13 ≠ 0)
    (minors : ∀ i i' j j' : Fin 14, 9 ≤ i → 9 ≤ i' → i ≤ 11 → i' ≤ 11 → j ≤ 12 → j' ≤ 12 →
      A i j * A i' j' = A i j' * A i' j)
    (nonzero : ∃ i j : Fin 14, 9 ≤ i ∧ i ≤ 11 ∧ j ≤ 12 ∧ A i j ≠ 0)
    (m : Fin 14) (hm : m = 3 ∨ m = 4) (v : Fin 14 → S K) (hv : ∀ i, i ≠ 0 → (A *ᵥ v) i = 0)
    (hvh : ∀ a, IsHomZ (v a) (w0 m - w0 a)) (t : S K) (ht : t * v m = 1) :
    (∃ f : Fin 4 → S K, ∀ a : S K,
      a • (Pi.single 0 1 : Fin 14 → S K) ∈ LinearMap.range A.mulVecLin ↔
        a ∈ Ideal.span (Set.range f)) ∧
    LinearMap.ker B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ Submodule.span (S K) {Pi.single 0 1} := by
  have hR := not_isField_S K
  have hI := mm_ne_bot K
  have hD := dep_S K
  have hB0 : B *ᵥ (Pi.single 0 1) = 0 := by
    ext1 i; rw [mulVec_single_one]; exact upB i 0 (Fin.zero_le _)
  have hA0 : A *ᵥ (Pi.single 0 1) = 0 := by
    ext1 i; rw [mulVec_single_one]; exact upA i 0 (Fin.zero_le _)
  obtain ⟨T, hT, hyT, hTr⟩ := existsT hR A upA corner minors nonzero
  obtain ⟨hC, Y, hY⟩ := existsY hI hD A B hAB hBA n1 n2 hB0 T hT y5 hyT
  -- the gradings
  let G5 : Gr K (Fin 5 → S K) := Gr.pi fun l : Fin 5 => w1 (Fin.natAdd 9 l)
  have hTg : ∀ d, ∀ x ∈ LinearMap.range T, G5.π d x ∈ LinearMap.range T := by
    intro d x hx
    rw [hTr] at hx ⊢
    obtain ⟨s, w, hw, rfl⟩ := hx
    refine ⟨hc (d - w0 13 - p) s, _, W1_graded A w0 w1 p hA d w hw, ?_⟩
    rw [G5.add]
    congr 1
    ext1 l
    change hc (d - w1 (Fin.natAdd 9 l)) (s * A (Fin.natAdd 9 l) 13) =
      hc (d - w0 13 - p) s * A (Fin.natAdd 9 l) 13
    rw [mul_comm s, hc_mul (hA _ _), mul_comm]
    congr 2; ring
  have hNg : ∀ d, ∀ x ∈ NN A, (Gr.pi w0).π d x ∈ NN A := by
    intro d x hx
    rw [mem_NN] at hx ⊢
    intro i hi
    rw [← Gr.pi_mulVec w0 (fun a => w1 a - p) A hA, Gr.pi_apply, hx i hi]
    have := hc_add (d - (w1 i - p)) (0 : S K) 0
    simpa using this
  obtain ⟨Y0, hY0, hY0'⟩ := Gr.homogenize ((Gr.pi w0).sub (NN A) hNg) (G5.quot _ hTg) (Gr.pi w1)
    (Gr.pi_idem w1) Y (Bto A B hAB) ((LinearMap.range T).mkQ ∘ₗ y5)
    (fun d q => Subtype.ext (Gr.pi_mulVec w1 w0 B hB d q))
    (fun d q => Gr.quot_mk G5 _ hTg d (y5 q)) hY
  -- homogeneous elements of small weight are killed
  have kill : ∀ (j : Fin 14) (x : NN A), j ≤ 4 →
      (∀ a, IsHomZ ((x : Fin 14 → S K) a) (w0 j - w0 a)) → Y0 x = 0 := by
    intro j x hj hx
    refine hY0' (w0 j) x (fun d hd => ?_) (fun z => ?_)
    · apply Subtype.ext
      ext1 a
      change hc (d - w0 a) ((x : Fin 14 → S K) a) = 0
      rw [hc_of_hom (hx a)]
      exact ite_eq_right (by omega)
    · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [Gr.quot_mk]
      have : G5.π (w0 j) z = 0 := by
        ext1 l
        refine hc_neg_deg _ ?_ _
        have h9 : j ≤ (Fin.natAdd 9 l : Fin 14) :=
          hj.trans (by clear * -; revert l; decide)
        exact sub_neg.2 (lt _ _ h9)
      rw [this, map_zero]
  have hsingle : ∀ j a : Fin 14, IsHomZ ((Pi.single j 1 : Fin 14 → S K) a) (w0 j - w0 a) := by
    intro j a
    by_cases h : a = j
    · subst h
      rw [Pi.single_eq_same, sub_self]
      exact Or.inr ⟨0, rfl, MvPolynomial.isHomogeneous_one _ _⟩
    · rw [Pi.single_eq_of_ne h]; exact Or.inl rfl
  have m0 : (Pi.single 0 1 : Fin 14 → S K) ∈ NN A := mem_NN.2 fun i hi => by rw [hA0]; rfl
  have m1 : (Pi.single 1 1 : Fin 14 → S K) ∈ NN A := mem_NN.2 fun i hi => by
    rw [mulVec_single_one]; exact col1 i hi
  have m2 : (Pi.single 2 1 : Fin 14 → S K) ∈ NN A := mem_NN.2 fun i hi => by
    rw [mulVec_single_one]; exact col2 i hi
  let ν : Fin 4 → NN A := ![⟨_, m0⟩, ⟨_, m1⟩, ⟨_, m2⟩, ⟨v, mem_NN.2 hv⟩]
  have hν : ∀ i, Y0 (ν i) = 0 := by
    intro i
    fin_cases i
    · exact kill 0 _ (by decide) (hsingle 0)
    · exact kill 1 _ (by decide) (hsingle 1)
    · exact kill 2 _ (by decide) (hsingle 2)
    · exact kill m _ (by rcases hm with rfl | rfl <;> decide) hvh
  let σ : (Fin 4 → S K) →ₗ[S K] NN A := Fintype.linearCombination (S K) ν
  have hσ : ∀ s, σ s = ∑ i, s i • ν i := fun s => Fintype.linearCombination_apply _ _ _
  have hσ' : ∀ s, (σ s : Fin 14 → S K) = s 0 • Pi.single 0 1 + s 1 • Pi.single 1 1 +
      s 2 • Pi.single 2 1 + s 3 • v := by
    intro s; rw [hσ, Fin.sum_univ_four]; rfl
  let ρ : (Fin 14 → S K) →ₗ[S K] (Fin 4 → S K) :=
    { toFun := fun x => ![x 0 - v 0 * (t * x m), x 1 - v 1 * (t * x m), x 2 - v 2 * (t * x m),
        t * x m]
      map_add' := fun x y => by
        ext1 i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by
        ext1 i
        fin_cases i <;> simp <;> ring }
  have hρ : ∀ x, ρ x = ![x 0 - v 0 * (t * x m), x 1 - v 1 * (t * x m), x 2 - v 2 * (t * x m),
        t * x m] := fun x => rfl
  refine core hR hI hD A B hAB hBA n1 hB0 hrk T hT hC y5 y5_surj Y0 hY0 σ ρ ?_ ?_ ?_
  · intro s
    have em : (σ s : Fin 14 → S K) m = s 3 * v m := by
      rw [hσ']; rcases hm with rfl | rfl <;> simp
    have e0 : (σ s : Fin 14 → S K) 0 = s 0 + s 3 * v 0 := by rw [hσ']; simp
    have e1 : (σ s : Fin 14 → S K) 1 = s 1 + s 3 * v 1 := by rw [hσ']; simp
    have e2 : (σ s : Fin 14 → S K) 2 = s 2 + s 3 * v 2 := by rw [hσ']; simp
    have et : t * (s 3 * v m) = s 3 := by linear_combination s 3 * ht
    rw [hρ, em, e0, e1, e2, et]
    ext1 i
    fin_cases i
    · simp; ring
    · simp; ring
    · simp; ring
    · simp
  · intro s
    rw [hσ, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hν, smul_zero]
  · have : (σ (Pi.single 0 1) : Fin 14 → S K) = Pi.single 0 1 := by
      rw [hσ']; simp
    rw [al_eq, this, hA0]; rfl

end CarlssonFour
