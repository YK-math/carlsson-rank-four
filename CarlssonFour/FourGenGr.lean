module

public import CarlssonFour.Defs

@[expose] public section

/-! Gradings by the integers and homogenisation of linear maps. -/

open Matrix MvPolynomial

namespace CarlssonFour

universe u

set_option linter.all false

variable {K : Type u} [Field K]

/-- homogeneous component of integer degree -/
noncomputable def hc (d : ℤ) (f : S K) : S K :=
  if 0 ≤ d then homogeneousComponent d.toNat f else 0

theorem coeff_hc (d : ℤ) (f : S K) (m : Fin 4 →₀ ℕ) :
    (hc d f).coeff m = if (m.degree : ℤ) = d then f.coeff m else 0 := by
  unfold hc
  split_ifs with h1 h2 h2
  · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by omega)]
  · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by omega)]
  · omega
  · simp

theorem hc_add (d : ℤ) (f g : S K) : hc d (f + g) = hc d f + hc d g := by
  ext m; simp only [MvPolynomial.coeff_add, coeff_hc]; split_ifs <;> simp

theorem hc_neg_deg (d : ℤ) (hd : d < 0) (f : S K) : hc d f = 0 := by
  unfold hc; rw [ite_eq_right (by omega)]

theorem hc_hc (d : ℤ) (f : S K) : hc d (hc d f) = hc d f := by
  ext m; simp only [coeff_hc]; split_ifs <;> simp

theorem hc_sum {ι : Type*} (s : Finset ι) (d : ℤ) (f : ι → S K) :
    hc d (∑ i ∈ s, f i) = ∑ i ∈ s, hc d (f i) := by
  ext m; simp only [MvPolynomial.coeff_sum, coeff_hc]; split_ifs <;> simp

theorem IsHomZ.coeff {a : S K} {e : ℤ} (ha : IsHomZ a e) (m : Fin 4 →₀ ℕ)
    (h : a.coeff m ≠ 0) : (m.degree : ℤ) = e := by
  rcases ha with rfl | ⟨n, rfl, hn⟩
  · simp at h
  · have := hn h
    rw [← this, Finsupp.degree_eq_weight_one]; rfl

theorem hc_mul {a : S K} {e : ℤ} (ha : IsHomZ a e) (d : ℤ) (f : S K) :
    hc d (a * f) = a * hc (d - e) f := by
  ext m
  rw [coeff_hc, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases h0 : a.coeff x.1 = 0
    · simp [h0]
    · have h1 := ha.coeff _ h0
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [coeff_hc, ite_eq_left]
      rw [← h2, map_add] at h
      push_cast at h; omega
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h0 : a.coeff x.1 = 0
    · simp [h0]
    · have h1 := ha.coeff _ h0
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [coeff_hc, ite_eq_right, mul_zero]
      intro h3; apply h
      rw [← h2, map_add]
      push_cast; omega

theorem hc_of_hom {a : S K} {e : ℤ} (ha : IsHomZ a e) (d : ℤ) :
    hc d a = if d = e then a else 0 := by
  ext m
  rw [coeff_hc]
  by_cases h0 : a.coeff m = 0
  · split_ifs <;> simp [h0]
  · have := ha.coeff _ h0
    subst this
    by_cases h : d = m.degree
    · simp [h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; simp

theorem isHomZ_C (a : K) : IsHomZ (C a : S K) 0 := Or.inr ⟨0, rfl, isHomogeneous_C _ _⟩
theorem isHomZ_X (i : Fin 4) : IsHomZ (X i : S K) 1 := Or.inr ⟨1, rfl, isHomogeneous_X _ _⟩

/-- A grading, given by projections. -/
structure Gr (K : Type u) [Field K] (M : Type u) [AddCommGroup M] [Module (S K) M] where
  π : ℤ → M → M
  add : ∀ d x y, π d (x + y) = π d x + π d y
  smulC : ∀ d (a : K) x, π d ((C a : S K) • x) = (C a : S K) • π d x
  smulX : ∀ d i x, π d ((X i : S K) • x) = (X i : S K) • π (d - 1) x
  fin : ∀ x, ∃ s : Finset ℤ, (∀ d ∉ s, π d x = 0) ∧ ∑ d ∈ s, π d x = x

namespace Gr
variable {M M' Q : Type u} [AddCommGroup M] [Module (S K) M] [AddCommGroup M'] [Module (S K) M']
  [AddCommGroup Q] [Module (S K) Q]

theorem map_zero (G : Gr K M) (d : ℤ) : G.π d 0 = 0 := by
  have := G.add d 0 0
  simpa using this

theorem supp (G : Gr K M) (G' : Gr K M') (Y : M →ₗ[S K] M') (x : M) :
    (Function.support fun d => G'.π d (Y (G.π d x))).Finite := by
  obtain ⟨s, hs, -⟩ := G.fin x
  refine s.finite_toSet.subset fun d hd => ?_
  by_contra h
  apply hd
  simp only
  rw [hs d h, _root_.map_zero, G'.map_zero]

/-- the degree preserving part of a linear map -/
noncomputable def homog (G : Gr K M) (G' : Gr K M') (Y : M →ₗ[S K] M') : M →ₗ[S K] M' where
  toFun x := ∑ᶠ d, G'.π d (Y (G.π d x))
  map_add' x y := by
    rw [← finsum_add_distrib (supp G G' Y x) (supp G G' Y y)]
    simp only [G.add, map_add, G'.add]
  map_smul' c := by
    have hadd : ∀ x y : M, ∑ᶠ d, G'.π d (Y (G.π d (x + y))) =
        ∑ᶠ d, G'.π d (Y (G.π d x)) + ∑ᶠ d, G'.π d (Y (G.π d y)) := by
      intro x y
      rw [← finsum_add_distrib (supp G G' Y x) (supp G G' Y y)]
      simp only [G.add, map_add, G'.add]
    simp only [RingHom.id_apply]
    induction c using MvPolynomial.induction_on with
    | C a =>
      intro x
      rw [smul_finsum' _ (supp G G' Y x)]
      simp only [G.smulC, map_smul, G'.smulC]
    | add p q hp hq =>
      intro x
      rw [add_smul, hadd, hp, hq, add_smul]
    | mul_X p i hp =>
      intro x
      rw [mul_smul, hp, mul_smul]
      congr 1
      rw [smul_finsum' _ (supp G G' Y x)]
      simp only [G.smulX, map_smul, G'.smulX]
      exact finsum_comp_equiv (Equiv.subRight (1 : ℤ))
        (f := fun d => (X i : S K) • G'.π d (Y (G.π d x)))

theorem homog_apply (G : Gr K M) (G' : Gr K M') (Y : M →ₗ[S K] M') (x : M) :
    homog G G' Y x = ∑ᶠ d, G'.π d (Y (G.π d x)) := rfl

theorem homogenize (G : Gr K M) (G' : Gr K M') (GQ : Gr K Q)
    (idem : ∀ d q, GQ.π d (GQ.π d q) = GQ.π d q) (Y : M →ₗ[S K] M') (g : Q →ₗ[S K] M)
    (h : Q →ₗ[S K] M') (hg : ∀ d q, G.π d (g q) = g (GQ.π d q))
    (hh : ∀ d q, G'.π d (h q) = h (GQ.π d q)) (hY : ∀ q, Y (g q) = h q) :
    ∃ Y0 : M →ₗ[S K] M', (∀ q, Y0 (g q) = h q) ∧
      ∀ (w : ℤ) (n : M), (∀ d, d ≠ w → G.π d n = 0) → (∀ z, G'.π w z = 0) → Y0 n = 0 := by
  refine ⟨homog G G' Y, fun q => ?_, fun w n hn hz => ?_⟩
  · rw [homog_apply]
    simp only [hg, hY, hh, idem]
    obtain ⟨s, hs, hs'⟩ := GQ.fin q
    rw [finsum_eq_sum_of_support_subset (s := s), ← map_sum, hs']
    intro d hd
    by_contra h'
    apply hd
    simp only
    rw [hs d h', _root_.map_zero]
  · rw [homog_apply]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hd : d = w
    · rw [hd, hz]
    · rw [hn d hd, _root_.map_zero, G'.map_zero]

/-- free module with weights -/
noncomputable def pi {n : ℕ} (w : Fin n → ℤ) : Gr K (Fin n → S K) where
  π d x a := hc (d - w a) (x a)
  add d x y := by ext1 a; simp [hc_add]
  smulC d c x := by
    ext1 a; simp only [Pi.smul_apply, smul_eq_mul]; rw [hc_mul (isHomZ_C c), sub_zero]
  smulX d i x := by
    ext1 a; simp only [Pi.smul_apply, smul_eq_mul]; rw [hc_mul (isHomZ_X i)]; congr 2; ring
  fin x := by
    classical
    refine ⟨Finset.univ.biUnion fun a => (x a).support.image fun m => (m.degree : ℤ) + w a,
      fun d hd => ?_, ?_⟩
    · ext a m
      rw [coeff_hc]
      split_ifs with h
      · by_contra h0
        apply hd
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨a, m, by simpa [mem_support_iff] using h0, by omega⟩
      · simp
    · ext a m
      rw [Finset.sum_apply, MvPolynomial.coeff_sum]
      simp only [coeff_hc]
      by_cases h0 : (x a).coeff m = 0
      · simp [h0]
      · rw [Finset.sum_eq_single ((m.degree : ℤ) + w a)]
        · simp
        · intro d _ hd
          rw [ite_eq_right (by omega)]
        · intro hd
          exfalso; apply hd
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨a, m, by simpa [mem_support_iff] using h0, by omega⟩

theorem pi_apply {n : ℕ} (w : Fin n → ℤ) (d : ℤ) (x : Fin n → S K) (a : Fin n) :
    (pi w).π d x a = hc (d - w a) (x a) := rfl

theorem pi_idem {n : ℕ} (w : Fin n → ℤ) (d : ℤ) (x : Fin n → S K) :
    (pi w).π d ((pi w).π d x) = (pi w).π d x := by
  ext1 a; simp only [pi_apply, hc_hc]

theorem pi_mulVec {m n : ℕ} (w : Fin n → ℤ) (w' : Fin m → ℤ) (B : Matrix (Fin m) (Fin n) (S K))
    (hB : ∀ a b, IsHomZ (B a b) (w b - w' a)) (d : ℤ) (x : Fin n → S K) :
    (pi w').π d (B.mulVec x) = B.mulVec ((pi w).π d x) := by
  ext1 a
  rw [pi_apply]
  simp only [Matrix.mulVec, dotProduct, hc_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hc_mul (hB a b), pi_apply]
  congr 2; ring

/-- graded submodule -/
def sub (G : Gr K M) (N : Submodule (S K) M) (hN : ∀ d, ∀ x ∈ N, G.π d x ∈ N) : Gr K N where
  π d x := ⟨G.π d x, hN d x x.2⟩
  add d x y := Subtype.ext (by simp [G.add])
  smulC d c x := Subtype.ext (by simp only [Submodule.coe_smul]; rw [G.smulC])
  smulX d c x := Subtype.ext (by simp only [Submodule.coe_smul]; rw [G.smulX])
  fin x := by
    obtain ⟨s, hs, hs'⟩ := G.fin x
    refine ⟨s, fun d hd => Subtype.ext (hs d hd), Subtype.ext ?_⟩
    rw [Submodule.coe_sum]; exact hs'

theorem quot_wd (G : Gr K M) (N : Submodule (S K) M) (hN : ∀ d, ∀ x ∈ N, G.π d x ∈ N) (d : ℤ)
    (z : M) : N.mkQ (G.π d (Quotient.out (N.mkQ z))) = N.mkQ (G.π d z) := by
  have h : (Quotient.out (N.mkQ z)) - z ∈ N := by
    rw [← Submodule.Quotient.eq]
    exact Quotient.out_eq _
  have h2 := hN d _ h
  have h3 := G.add d (Quotient.out (N.mkQ z) - z) z
  rw [sub_add_cancel] at h3
  have h4 : N.mkQ (G.π d (Quotient.out (N.mkQ z) - z)) = 0 := (Submodule.Quotient.mk_eq_zero N).2 h2
  rw [h3, map_add, h4, zero_add]

/-- quotient by a graded submodule -/
noncomputable def quot (G : Gr K M) (N : Submodule (S K) M) (hN : ∀ d, ∀ x ∈ N, G.π d x ∈ N) :
    Gr K (M ⧸ N) where
  π d x := N.mkQ (G.π d (Quotient.out x))
  add d x y := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    rw [← map_add, quot_wd G N hN, quot_wd G N hN, quot_wd G N hN, G.add, map_add]
  smulC d c x := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, quot_wd G N hN, quot_wd G N hN, G.smulC, map_smul]
  smulX d c x := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, quot_wd G N hN, quot_wd G N hN, G.smulX, map_smul]
  fin x := by
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    obtain ⟨s, hs, hs'⟩ := G.fin x
    refine ⟨s, fun d hd => by rw [quot_wd G N hN, hs d hd, _root_.map_zero], ?_⟩
    simp only [quot_wd G N hN]
    rw [← map_sum, hs']

theorem quot_mk (G : Gr K M) (N : Submodule (S K) M) (hN : ∀ d, ∀ x ∈ N, G.π d x ∈ N) (d : ℤ)
    (z : M) : (G.quot N hN).π d (N.mkQ z) = N.mkQ (G.π d z) := quot_wd G N hN d z

end Gr

end CarlssonFour
