module

public import CarlssonFour.KoszulAux

@[expose] public section

/-! Dual exactness, reduction modulo an ideal, cones. -/

set_option linter.unusedSimpArgs false

namespace CarlssonFour
namespace Ksz

universe u
section
variable {R : Type u} [CommRing R] (f : Fin 4 → R) {V : Type u} [AddCommGroup V] [Module R V]

lemma d1_s (v : V) (i : Fin 4) : d1 f V (Pi.single i v) = f i • v := by
  fin_cases i <;> simp [d1, Pi.single_apply]
lemma d2_s0 (v : V) : d2 f V (Pi.single 0 v) = Pi.single 1 (f 0 • v) - Pi.single 0 (f 1 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d2_s1 (v : V) : d2 f V (Pi.single 1 v) = Pi.single 2 (f 0 • v) - Pi.single 0 (f 2 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d2_s2 (v : V) : d2 f V (Pi.single 2 v) = Pi.single 3 (f 0 • v) - Pi.single 0 (f 3 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d2_s3 (v : V) : d2 f V (Pi.single 3 v) = Pi.single 2 (f 1 • v) - Pi.single 1 (f 2 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d2_s4 (v : V) : d2 f V (Pi.single 4 v) = Pi.single 3 (f 1 • v) - Pi.single 1 (f 3 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d2_s5 (v : V) : d2 f V (Pi.single 5 v) = Pi.single 3 (f 2 • v) - Pi.single 2 (f 3 • v) := by
  ext i; fin_cases i <;> simp [d2, Pi.single_apply]
lemma d3_s0 (v : V) : d3 f V (Pi.single 0 v) =
    Pi.single 0 (f 2 • v) - Pi.single 1 (f 1 • v) + Pi.single 3 (f 0 • v) := by
  ext i; fin_cases i <;> simp [d3, Pi.single_apply]
lemma d3_s1 (v : V) : d3 f V (Pi.single 1 v) =
    Pi.single 0 (f 3 • v) - Pi.single 2 (f 1 • v) + Pi.single 4 (f 0 • v) := by
  ext i; fin_cases i <;> simp [d3, Pi.single_apply]
lemma d3_s2 (v : V) : d3 f V (Pi.single 2 v) =
    Pi.single 1 (f 3 • v) - Pi.single 2 (f 2 • v) + Pi.single 5 (f 0 • v) := by
  ext i; fin_cases i <;> simp [d3, Pi.single_apply]
lemma d3_s3 (v : V) : d3 f V (Pi.single 3 v) =
    Pi.single 3 (f 3 • v) - Pi.single 4 (f 2 • v) + Pi.single 5 (f 1 • v) := by
  ext i; fin_cases i <;> simp [d3, Pi.single_apply]
lemma d4_s (v : V) : d4 f V v = Pi.single 3 (f 0 • v) - Pi.single 2 (f 1 • v)
    + Pi.single 1 (f 2 • v) - Pi.single 0 (f 3 • v) := by
  ext i; fin_cases i <;> simp [d4, Pi.single_apply]

lemma sm (r : R) {n : ℕ} (i : Fin n) (v : V) :
    (Pi.single i (r • v) : Fin n → V) = r • Pi.single i v := by
  ext j; by_cases h : j = i <;> simp [Pi.single_apply, h]

/-- components -/
def cmp {T : Type u} [AddCommGroup T] [Module R T] {n : ℕ} (μ : (Fin n → V) →ₗ[R] T) (i : Fin n) :
    V →ₗ[R] T := μ ∘ₗ LinearMap.single R (fun _ => V) i

lemma dual1 (E : LinearMap.ker (d3 f (V →ₗ[R] V)) = LinearMap.range (d4 f (V →ₗ[R] V)))
    (μ : (Fin 4 → V) →ₗ[R] V) (h : ∀ w, μ (d2 f V w) = 0) :
    ∃ c : V →ₗ[R] V, ∀ l, μ l = c (d1 f V l) := by
  have h0 v := h (Pi.single 0 v)
  have h1 v := h (Pi.single 1 v)
  have h2 v := h (Pi.single 2 v)
  have h3 v := h (Pi.single 3 v)
  have h4 v := h (Pi.single 4 v)
  have h5 v := h (Pi.single 5 v)
  simp only [d2_s0, d2_s1, d2_s2, d2_s3, d2_s4, d2_s5, sm, map_sub, map_smul] at h0 h1 h2 h3 h4 h5
  have : (![-cmp μ 3, cmp μ 2, -cmp μ 1, cmp μ 0] : Fin 4 → V →ₗ[R] V) ∈
      LinearMap.ker (d3 f (V →ₗ[R] V)) := by
    rw [LinearMap.mem_ker]
    ext i v
    fin_cases i <;> simp [d3, cmp]
    · linear_combination (norm := module) (-1 : R) • h5 v
    · linear_combination (norm := module) (1 : R) • h4 v
    · linear_combination (norm := module) (-1 : R) • h3 v
    · linear_combination (norm := module) (-1 : R) • h2 v
    · linear_combination (norm := module) (1 : R) • h1 v
    · linear_combination (norm := module) (-1 : R) • h0 v
  rw [E] at this
  obtain ⟨c, hc⟩ := this
  refine ⟨c, fun l => ?_⟩
  have : μ = c ∘ₗ d1 f V := by
    refine LinearMap.pi_ext fun i v => ?_
    simp only [LinearMap.comp_apply, d1_s, map_smul]
    have c0 := LinearMap.congr_fun (congrFun hc 0) v
    have c1 := LinearMap.congr_fun (congrFun hc 1) v
    have c2 := LinearMap.congr_fun (congrFun hc 2) v
    have c3 := LinearMap.congr_fun (congrFun hc 3) v
    simp [d4, cmp] at c0 c1 c2 c3
    fin_cases i <;> simp [*]
  exact LinearMap.congr_fun this l

lemma dual2 (E : LinearMap.ker (d2 f (V →ₗ[R] V)) = LinearMap.range (d3 f (V →ₗ[R] V)))
    (μ : (Fin 6 → V) →ₗ[R] V) (h : ∀ w, μ (d3 f V w) = 0) :
    ∃ b : (Fin 4 → V) →ₗ[R] V, ∀ l, μ l = b (d2 f V l) := by
  have h0 v := h (Pi.single 0 v)
  have h1 v := h (Pi.single 1 v)
  have h2 v := h (Pi.single 2 v)
  have h3 v := h (Pi.single 3 v)
  simp only [d3_s0, d3_s1, d3_s2, d3_s3, sm, map_sub, map_add, map_smul] at h0 h1 h2 h3
  have : (![cmp μ 5, -cmp μ 4, cmp μ 3, cmp μ 2, -cmp μ 1, cmp μ 0] : Fin 6 → V →ₗ[R] V) ∈
      LinearMap.ker (d2 f (V →ₗ[R] V)) := by
    rw [LinearMap.mem_ker]
    ext i v
    fin_cases i <;> simp [d2, cmp]
    · linear_combination (norm := module) (-1 : R) • h3 v
    · linear_combination (norm := module) (1 : R) • h2 v
    · linear_combination (norm := module) (-1 : R) • h1 v
    · linear_combination (norm := module) (1 : R) • h0 v
  rw [E] at this
  obtain ⟨t, ht⟩ := this
  refine ⟨-t 3 ∘ₗ LinearMap.proj 0 + t 2 ∘ₗ LinearMap.proj 1 - t 1 ∘ₗ LinearMap.proj 2
    + t 0 ∘ₗ LinearMap.proj 3, fun l => ?_⟩
  have : μ = (-t 3 ∘ₗ LinearMap.proj 0 + t 2 ∘ₗ LinearMap.proj 1 - t 1 ∘ₗ LinearMap.proj 2
    + t 0 ∘ₗ LinearMap.proj 3) ∘ₗ d2 f V := by
    refine LinearMap.pi_ext fun i v => ?_
    have c0 := LinearMap.congr_fun (congrFun ht 0) v
    have c1 := LinearMap.congr_fun (congrFun ht 1) v
    have c2 := LinearMap.congr_fun (congrFun ht 2) v
    have c3 := LinearMap.congr_fun (congrFun ht 3) v
    have c4 := LinearMap.congr_fun (congrFun ht 4) v
    have c5 := LinearMap.congr_fun (congrFun ht 5) v
    simp [d3, cmp] at c0 c1 c2 c3 c4 c5
    fin_cases i <;> simp [d2, Pi.single_apply]
    · linear_combination (norm := module) (-1 : R) • c5
    · linear_combination (norm := module) (1 : R) • c4
    · linear_combination (norm := module) (-1 : R) • c3
    · linear_combination (norm := module) (-1 : R) • c2
    · linear_combination (norm := module) (1 : R) • c1
    · linear_combination (norm := module) (-1 : R) • c0
  exact LinearMap.congr_fun this l

/-! ### the submodule `I M` -/
variable (I : Ideal R)
/-- `I M` -/
def N (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M := I • ⊤

variable {I} {M M' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
lemma N_smul {r : R} (hr : r ∈ I) (x : M) : r • x ∈ N I M := Submodule.smul_mem_smul hr trivial
lemma N_map (g : M →ₗ[R] M') {x : M} (hx : x ∈ N I M) : g x ∈ N I M' := by
  have : (N I M).map g ≤ N I M' := by
    rw [N, Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
  exact this ⟨x, hx, rfl⟩
lemma N_prod {x : M × M'} : x ∈ N I (M × M') ↔ x.1 ∈ N I M ∧ x.2 ∈ N I M' := by
  refine ⟨fun h => ⟨N_map (LinearMap.fst R M M') h, N_map (LinearMap.snd R M M') h⟩, fun h => ?_⟩
  have : x = LinearMap.inl R M M' x.1 + LinearMap.inr R M M' x.2 := by ext <;> simp
  rw [this]
  exact add_mem (N_map _ h.1) (N_map _ h.2)
lemma N_pi {n : ℕ} {x : Fin n → M} : x ∈ N I (Fin n → M) ↔ ∀ i, x i ∈ N I M := by
  refine ⟨fun h i => N_map (LinearMap.proj i : (Fin n → M) →ₗ[R] M) h, fun h => ?_⟩
  have : x = ∑ i, LinearMap.single R (fun _ => M) i (x i) := by
    simp [LinearMap.single_apply, Finset.univ_sum_single]
  rw [this]
  exact sum_mem fun i _ => N_map _ (h i)
lemma N_self {x : R} : x ∈ N I R ↔ x ∈ I := by simp [N]
lemma N_of_cmp {n : ℕ} (g : (Fin n → M) →ₗ[R] M') (h : ∀ i v, g (Pi.single i v) ∈ N I M')
    (l : Fin n → M) : g l ∈ N I M' := by
  have : l = ∑ i, Pi.single i (l i) := (Finset.univ_sum_single l).symm
  rw [this, map_sum]
  exact sum_mem fun i _ => h i _
lemma N_d1 (hf : ∀ i, f i ∈ I) (l) : d1 f V l ∈ N I V := by
  simp only [d1, LinearMap.coe_mk, AddHom.coe_mk]
  exact add_mem (add_mem (add_mem (N_smul (hf _) _) (N_smul (hf _) _)) (N_smul (hf _) _))
    (N_smul (hf _) _)
lemma N_d2 (hf : ∀ i, f i ∈ I) (l) : d2 f V l ∈ N I (Fin 4 → V) := by
  have s (i) (v : V) := N_smul (hf i) v
  refine N_pi.2 fun i => ?_
  fin_cases i <;> simp only [d2, LinearMap.coe_mk, AddHom.coe_mk]
  · exact sub_mem (sub_mem (neg_mem (s _ _)) (s _ _)) (s _ _)
  · exact sub_mem (sub_mem (s _ _) (s _ _)) (s _ _)
  · exact sub_mem (add_mem (s _ _) (s _ _)) (s _ _)
  · exact add_mem (add_mem (s _ _) (s _ _)) (s _ _)
lemma N_d3 (hf : ∀ i, f i ∈ I) (l) : d3 f V l ∈ N I (Fin 6 → V) := by
  have s (i) (v : V) := N_smul (hf i) v
  refine N_pi.2 fun i => ?_
  fin_cases i <;> simp only [d3, LinearMap.coe_mk, AddHom.coe_mk]
  · exact add_mem (s _ _) (s _ _)
  · exact add_mem (neg_mem (s _ _)) (s _ _)
  · exact sub_mem (neg_mem (s _ _)) (s _ _)
  · exact add_mem (s _ _) (s _ _)
  · exact sub_mem (s _ _) (s _ _)
  · exact add_mem (s _ _) (s _ _)
lemma N_d4 (hf : ∀ i, f i ∈ I) (l) : d4 f V l ∈ N I (Fin 4 → V) := by
  have s (i) (v : V) := N_smul (hf i) v
  refine N_pi.2 fun i => ?_
  fin_cases i <;> simp only [d4, LinearMap.coe_mk, AddHom.coe_mk]
  · exact neg_mem (s _ _)
  · exact s _ _
  · exact neg_mem (s _ _)
  · exact s _ _

lemma star (hf : ∀ i, f i ∈ I) (E : LinearMap.ker (d1 f V) = LinearMap.range (d2 f V))
    (v : Fin 4 → V) (h : f 0 • v 0 + f 1 • v 1 + f 2 • v 2 + f 3 • v 3 = 0) (i) : v i ∈ N I V := by
  have : v ∈ LinearMap.ker (d1 f V) := h
  rw [E] at this
  obtain ⟨w, rfl⟩ := this
  exact N_pi.1 (N_d2 f hf w) i

lemma dual3 (hf : ∀ i, f i ∈ I) (E : LinearMap.ker (d1 f V) = LinearMap.range (d2 f V))
    (μ : (Fin 4 → V) →ₗ[R] V) (h : ∀ s, μ (d4 f V s) = 0) (l) : μ l ∈ N I V := by
  refine N_of_cmp _ (fun i v => ?_) l
  have hv := h v
  simp only [d4_s, sm, map_sub, map_add, map_smul] at hv
  have := star f hf E ![μ (Pi.single 3 v), -μ (Pi.single 2 v), μ (Pi.single 1 v),
    -μ (Pi.single 0 v)] (by
      simp; linear_combination (norm := module) (1 : R) • hv)
  fin_cases i
  · exact neg_mem_iff.1 (this 3)
  · exact this 2
  · exact neg_mem_iff.1 (this 1)
  · exact this 0

/-- acyclicity descends modulo a non-zero-divisor -/
lemma acyc_step [Module.Free R M] (D : M →ₗ[R] M) (hD : ∀ x, D (D x) = 0) (I : Ideal R) (c : R)
    (hc : ∀ a, c * a ∈ I → a ∈ I) (h : ∀ x, D x ∈ N I M → ∃ z, x - D z ∈ N I M)
    (x : M) (hx : D x ∈ N (I ⊔ Ideal.span {c}) M) : ∃ z, x - D z ∈ N (I ⊔ Ideal.span {c}) M := by
  have hc' (y : M) (hy : c • y ∈ N I M) : y ∈ N I M := by
    let b := Module.Free.chooseBasis R M
    have key (z : M) : z ∈ N I M ↔ ∀ i, b.repr z i ∈ I := by
      refine ⟨fun h i => N_self.1 (N_map (b.coord i) h), fun h => ?_⟩
      rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
      exact sum_mem fun i _ => N_smul (h i) _
    rw [key] at hy ⊢
    intro i
    have := hy i
    rw [map_smul] at this
    exact hc _ this
  have hle : N I M ≤ N (I ⊔ Ideal.span {c}) M := Submodule.smul_mono_left le_sup_left
  rw [N, Submodule.sup_smul, Submodule.mem_sup] at hx
  obtain ⟨i, hi, w, hw, e⟩ := hx
  rw [Submodule.ideal_span_singleton_smul] at hw
  obtain ⟨y, -, rfl⟩ := hw
  change i + c • y = D x at e
  have h1 : c • D y ∈ N I M := by
    have : c • D y = - D i := by
      have := congrArg D e
      rw [hD, map_add, map_smul] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [this]; exact neg_mem (N_map D hi)
  obtain ⟨z, hz⟩ := h y (hc' _ h1)
  obtain ⟨w, hw⟩ := h (x - c • z) (by
    have : D (x - c • z) = i + c • (y - D z) := by
      rw [map_sub, map_smul, ← e]; module
    rw [this]; exact add_mem hi (Submodule.smul_mem _ _ hz))
  refine ⟨w, ?_⟩
  have : x - D w = (x - c • z - D w) + c • z := by abel
  rw [this]
  exact add_mem (hle hw) (N_smul (le_sup_right (a := I) (Ideal.mem_span_singleton_self c)) z)

lemma acyc_mm {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module (S K) M]
    [Module.Free (S K) M] (D : M →ₗ[S K] M) (hD : ∀ x, D (D x) = 0)
    (h : ∀ x, D x = 0 → ∃ z, x = D z) (x : M) (hx : D x ∈ N (mm K) M) :
    ∃ z, x - D z ∈ N (mm K) M := by
  classical
  have key (s : Finset (Fin 4)) : ∀ x, D x ∈ N (Ideal.span (MvPolynomial.X '' (s : Set (Fin 4))) : Ideal (S K)) M →
      ∃ z, x - D z ∈ N (Ideal.span (MvPolynomial.X '' (s : Set (Fin 4))) : Ideal (S K)) M := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      simp [N] at hx ⊢
      obtain ⟨z, hz⟩ := h x hx
      exact ⟨z, by rw [← hz, sub_self]⟩
    | insert a s ha ih =>
      have e : (Ideal.span (MvPolynomial.X '' ((insert a s : Finset (Fin 4)) : Set (Fin 4))) : Ideal (S K))
          = Ideal.span (MvPolynomial.X '' (s : Set (Fin 4))) ⊔ Ideal.span {MvPolynomial.X a} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]
      rw [e]
      refine acyc_step D hD _ _ (fun b hb => ?_) ih
      rw [MvPolynomial.mem_ideal_span_X_image] at hb ⊢
      intro m hm
      obtain ⟨i, hi, h'⟩ := hb (Finsupp.single a 1 + m) (by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rwa [MvPolynomial.coeff_X_mul])
      refine ⟨i, hi, ?_⟩
      have : a ≠ i := by rintro rfl; exact ha hi
      simpa [Finsupp.single_apply, this] using h'
  have := key Finset.univ x
  rw [Finset.coe_univ, Set.image_univ] at this
  exact this hx

/-! ### cones -/
variable {F L L' : Type u} [AddCommGroup F] [Module R F] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L']
/-- the cone -/
def cone (D : F →ₗ[R] F) (φ : L →ₗ[R] F) : F × L →ₗ[R] F × L :=
  LinearMap.inl R F L ∘ₗ D.coprod φ
@[simp] lemma cone_apply (D : F →ₗ[R] F) (φ : L →ₗ[R] F) (y : F) (l : L) :
    cone D φ (y, l) = (D y + φ l, 0) := by simp [cone]

/-- `φ` generates the homology of `D`. -/
structure St (D : F →ₗ[R] F) (φ : L →ₗ[R] F) : Prop where
  sq : ∀ x, D (D x) = 0
  cyc : ∀ l, D (φ l) = 0
  gen : ∀ x, D x = 0 → ∃ y l, x = D y + φ l

lemma St.step {D : F →ₗ[R] F} {φ : L →ₗ[R] F} (h : St D φ) (δ : L' →ₗ[R] L)
    [Module.Projective R L'] (hδ : ∀ l, (∃ y, φ l = D y) ↔ ∃ l', l = δ l') :
    ∃ x : L' →ₗ[R] F, (∀ l', D (x l') + φ (δ l') = 0) ∧ St (cone D φ) (x.prod δ) ∧
      ∀ l', (∃ y, (x.prod δ) l' = cone D φ y) ↔ δ l' = 0 := by
  have hr (l') : -(φ ∘ₗ δ) l' ∈ LinearMap.range D := by
    obtain ⟨y, hy⟩ := (hδ (δ l')).2 ⟨l', rfl⟩
    exact ⟨-y, by rw [map_neg, ← hy]; rfl⟩
  obtain ⟨x, hx⟩ := Module.projective_lifting_property D.rangeRestrict
    ((-(φ ∘ₗ δ)).codRestrict (LinearMap.range D) hr) D.surjective_rangeRestrict
  have hx' (l') : D (x l') + φ (δ l') = 0 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hx l')
    change D (x l') = -(φ (δ l')) at this
    rw [this, neg_add_cancel]
  refine ⟨x, hx', ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨y, l⟩; simp [h.sq, h.cyc]
  · intro l'; simp [hx']
  · rintro ⟨y, l⟩ hy
    simp only [cone_apply, Prod.mk_eq_zero, and_true] at hy
    obtain ⟨l', rfl⟩ := (hδ l).1 ⟨-y, by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hy⟩
    obtain ⟨z, m, hz⟩ := h.gen (y - x l') (by
      rw [map_sub, sub_eq_zero]; exact add_right_cancel (hy.trans (hx' l').symm))
    refine ⟨(z, m), l', ?_⟩
    simp [← hz]
  · intro l'
    constructor
    · rintro ⟨⟨y, l⟩, hy⟩
      simp at hy; exact hy.2
    · intro h0
      have := hx' l'
      rw [h0, map_zero, add_zero] at this
      obtain ⟨z, m, hz⟩ := h.gen _ this
      exact ⟨(z, m), by simp [h0, hz]⟩

end
end Ksz
end CarlssonFour
