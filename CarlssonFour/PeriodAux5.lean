module

public import CarlssonFour.PeriodAux2

@[expose] public section

/-! Homogeneity over `S[Z]`, triangularity, base change. -/

open Matrix

set_option linter.unusedSectionVars false

namespace CarlssonFour.Per

universe u
variable {k : Type u} [Field k]

section Hom

/-- homogeneous of degree `e`, where `Z` has degree one -/
def HP (F : Polynomial (S k)) (e : ℤ) : Prop :=
  ∀ i m, (F.coeff i).coeff m ≠ 0 → ((Finsupp.degree m : ℕ) : ℤ) + i = e

theorem HP.isHomZ {F : Polynomial (S k)} {e : ℤ} (h : HP F e) (i : ℕ) :
    IsHomZ (F.coeff i) (e - i) := by
  by_cases h0 : F.coeff i = 0
  · exact Or.inl h0
  · obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h0
    refine Or.inr ⟨Finsupp.degree m, by have := h i m hm; omega, ?_⟩
    intro m' hm'
    have h1 := h i m hm
    have h2 := h i m' hm'
    have h3 : Finsupp.degree m' = Finsupp.degree m := by omega
    rw [← h3, Finsupp.degree_eq_weight_one]; rfl

theorem HP.zero (e : ℤ) : HP (0 : Polynomial (S k)) e := by intro i m h; simp at h

theorem HP.add {F G : Polynomial (S k)} {e : ℤ} (hF : HP F e) (hG : HP G e) : HP (F + G) e := by
  intro i m h
  by_contra h'
  exact h (by rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, not_not.1 (mt (hF i m) h'),
    not_not.1 (mt (hG i m) h'), add_zero])

theorem HP.neg {F : Polynomial (S k)} {e : ℤ} (hF : HP F e) : HP (-F) e := by
  intro i m h
  exact hF i m (by simpa using h)

theorem HP.sub {F G : Polynomial (S k)} {e : ℤ} (hF : HP F e) (hG : HP G e) : HP (F - G) e := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

theorem HP.sum {κ : Type*} (s : Finset κ) {F : κ → Polynomial (S k)} {e : ℤ}
    (hF : ∀ i ∈ s, HP (F i) e) : HP (∑ i ∈ s, F i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HP.zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem HP.mul {F G : Polynomial (S k)} {e f : ℤ} (hF : HP F e) (hG : HP G f) :
    HP (F * G) (e + f) := by
  intro i m h
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum] at h
  obtain ⟨⟨i1, i2⟩, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨⟨m1, m2⟩, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hF i1 m1 (left_ne_zero_of_mul h)
  have h2 := hG i2 m2 (right_ne_zero_of_mul h)
  replace hi : i1 + i2 = i := by simpa using hi
  replace hm : m1 + m2 = m := by simpa using hm
  rw [← hi, ← hm, map_add]; push_cast; omega

theorem HP.cst (a : k) : HP (Polynomial.C (MvPolynomial.C a : S k)) 0 := by
  classical
  intro i m h
  rw [Polynomial.coeff_C] at h
  split_ifs at h with hi
  · rw [MvPolynomial.coeff_C] at h
    split_ifs at h with hm
    · subst hi; subst hm; simp
    · simp at h
  · simp at h

theorem HP.one : HP (1 : Polynomial (S k)) 0 := by simpa using HP.cst (1 : k)

theorem HP.X : HP (Polynomial.X : Polynomial (S k)) 1 := by
  classical
  intro i m h
  rw [Polynomial.coeff_X] at h
  split_ifs at h with hi
  · rw [MvPolynomial.coeff_one] at h
    split_ifs at h with hm
    · subst hi; subst hm; simp
    · simp at h
  · simp at h

theorem HP.CX (c : Fin 4) : HP (Polynomial.C (MvPolynomial.X c : S k)) 1 := by
  classical
  intro i m h
  rw [Polynomial.coeff_C] at h
  split_ifs at h with hi
  · rw [MvPolynomial.coeff_X] at h
    split_ifs at h with hm
    · subst hi; subst hm; simp
    · simp at h
  · simp at h

/-- homogeneous matrices for weights of rows and columns -/
def MH {α β : Type*} (w₁ : α → ℤ) (w₂ : β → ℤ) (M : Matrix α β (Polynomial (S k))) : Prop :=
  ∀ a b, HP (M a b) (w₂ b - w₁ a)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] {w₁ : α → ℤ}
  {w₂ : β → ℤ} {w₃ : γ → ℤ}

theorem MH.mul {M : Matrix α β (Polynomial (S k))} {N : Matrix β γ (Polynomial (S k))}
    (hM : MH w₁ w₂ M) (hN : MH w₂ w₃ N) : MH w₁ w₃ (M * N) := by
  intro a b
  rw [Matrix.mul_apply]
  refine HP.sum _ fun c _ => ?_
  have := (hM a c).mul (hN c b)
  rwa [show w₂ c - w₁ a + (w₃ b - w₂ c) = w₃ b - w₁ a by ring] at this

theorem MH.one : MH w₁ w₁ (1 : Matrix α α (Polynomial (S k))) := by
  intro a b
  by_cases h : a = b
  · subst h; rw [one_apply_eq, sub_self]; exact HP.one
  · rw [one_apply_ne h]; exact HP.zero _

theorem MH.neg {M : Matrix α β (Polynomial (S k))} (hM : MH w₁ w₂ M) : MH w₁ w₂ (-M) :=
  fun a b => (hM a b).neg

theorem MH.pow {M : Matrix α α (Polynomial (S k))} (hM : MH w₁ w₁ M) (n : ℕ) :
    MH w₁ w₁ (M ^ n) := by
  induction n with
  | zero => simpa using MH.one
  | succ n ih => rw [pow_succ]; exact ih.mul hM

theorem MH.sum {κ : Type*} (s : Finset κ) {M : κ → Matrix α β (Polynomial (S k))}
    (hM : ∀ i ∈ s, MH w₁ w₂ (M i)) : MH w₁ w₂ (∑ i ∈ s, M i) := by
  intro a b
  rw [Matrix.sum_apply]; exact HP.sum _ fun i hi => hM i hi a b

/-- constant matrices are homogeneous when they preserve weights -/
theorem MH.cst {M : Matrix α β k} (h : ∀ a b, M a b ≠ 0 → w₁ a = w₂ b) :
    MH w₁ w₂ (M.map (algebraMap k (Polynomial (S k)))) := by
  intro a b
  by_cases h0 : M a b = 0
  · rw [Matrix.map_apply, h0, map_zero]; exact HP.zero _
  · rw [h a b h0, sub_self]; exact HP.cst _

/-- all entries of degree `e` -/
def EH {α β : Type*} (e : ℤ) (M : Matrix α β (Polynomial (S k))) : Prop := ∀ a b, HP (M a b) e

theorem EH.pow {M : Matrix α α (Polynomial (S k))} {e : ℤ} (hM : EH e M) (n : ℕ) :
    EH (n * e) (M ^ n) := by
  induction n with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h; simpa using HP.one
    · rw [pow_zero, one_apply_ne h]; exact HP.zero _
  | succ n ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    refine HP.sum _ fun c _ => ?_
    have := (ih a c).mul (hM c b)
    rwa [show (n : ℤ) * e + e = ((n + 1 : ℕ) : ℤ) * e by push_cast; ring] at this

end Hom

section Tri
variable {R : Type*} [CommRing R] {m : ℕ}

/-- upper triangular with constant diagonal -/
def UT (v : R) (M : Matrix (Fin m) (Fin m) R) : Prop :=
  (∀ a b, b < a → M a b = 0) ∧ ∀ a, M a a = v

theorem UT.mul {v w : R} {M N : Matrix (Fin m) (Fin m) R} (hM : UT v M) (hN : UT w N) :
    UT (v * w) (M * N) := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rcases lt_or_ge c a with h | h
    · rw [hM.1 a c h, zero_mul]
    · rw [hN.1 c b (lt_of_lt_of_le hab h), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a, hM.2, hN.2]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [hM.1 a c h, zero_mul]
      · rw [hN.1 c a h, mul_zero]
    · simp

theorem UT.pow {v : R} {M : Matrix (Fin m) (Fin m) R} (hM : UT v M) (n : ℕ) :
    UT (v ^ n) (M ^ n) := by
  induction n with
  | zero => exact ⟨fun a b h => by rw [pow_zero, one_apply_ne h.ne'], fun a => by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hM

end Tri

section DegLe
variable {W : Type*} [CommRing W] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] {q₁ : α → ℤ} {q₂ : β → ℤ} {q₃ : γ → ℤ}

/-- entries of degree at most `e` -/
def DegLe (q₁ : α → ℤ) (q₂ : β → ℤ) (e : ℤ) (M : Matrix α β W) :
    Prop := ∀ a b, M a b ≠ 0 → q₁ a ≤ q₂ b + e

theorem DegLe.mul {e f : ℤ} {M : Matrix α β W} {N : Matrix β γ W} (hM : DegLe q₁ q₂ e M)
    (hN : DegLe q₂ q₃ f N) : DegLe q₁ q₃ (e + f) (M * N) := by
  intro a b h
  rw [Matrix.mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM a c (left_ne_zero_of_mul hc)
  have h2 := hN c b (right_ne_zero_of_mul hc)
  omega

theorem Deg.le {e : ℤ} {M : Matrix α β W} (h : Deg q₁ q₂ e M) : DegLe q₁ q₂ e M :=
  fun a b h0 => (h a b h0).le

theorem DegLe.geom {x : Matrix α α W} (h : Deg q₁ q₁ (-1) x) (N : ℕ) :
    DegLe q₁ q₁ 0 (∑ i ∈ Finset.range N, (-x) ^ i) := by
  intro a b h0
  rw [Matrix.sum_apply] at h0
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have := h.neg.pow c a b hc
  omega

end DegLe

section Frob
variable {A : Type*} [Ring A] {p : ℕ}

theorem frob (hp : p.Prime) (h0 : (p : A) = 0) {x y : A} (h : Commute x y) :
    (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, hr⟩ := h.exists_add_pow_prime_eq hp
  rw [hr, h0]; simp

theorem frob_sum (hp : p.Prime) (h0 : (p : A) = 0) {κ : Type*} (s : Finset κ) (f : κ → A)
    (hc : ∀ i j, Commute (f i) (f j)) (hf : ∀ i, f i ^ p = 0) : (∑ i ∈ s, f i) ^ p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frob hp h0 (Commute.sum_right _ _ _ fun i _ => hc a i), hf, ih,
      add_zero]

end Frob

section Ideal
variable {R : Type*} [CommRing R] {I : Ideal R} {α β γ : Type*} [Fintype β]

/-- entries in an ideal -/
def IM (I : Ideal R) (M : Matrix α β R) : Prop := ∀ a b, M a b ∈ I

theorem IM.mul_right {M : Matrix α β R} (h : IM I M) (N : Matrix β γ R) : IM I (M * N) := by
  intro a b
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => I.mul_mem_right _ (h a c)

theorem IM.mul_left {M : Matrix β γ R} (h : IM I M) (N : Matrix α β R) : IM I (N * M) := by
  intro a b
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => I.mul_mem_left _ (h c b)

theorem IM.sub {M N : Matrix α β R} (h : IM I M) (h' : IM I N) : IM I (M - N) :=
  fun a b => I.sub_mem (h a b) (h' a b)

end Ideal

section Map
variable {W V : Type*} [CommRing W] [CommRing V] (f : W →+* V) {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]

theorem Ctr.map {d H : Matrix α α W} {j : Matrix α β W} {r : Matrix β α W} (C : Ctr d H j r) :
    Ctr (d.map f) (H.map f) (j.map f) (r.map f) := by
  constructor
  · rw [← Matrix.map_mul, C.rj]; exact Matrix.map_one _ (map_zero f) (map_one f)
  · rw [← Matrix.map_mul, C.hom, ← Matrix.map_mul, ← Matrix.map_mul]
    change f.mapMatrix _ = _
    rw [map_sub, map_sub, map_one]; rfl
  · rw [← Matrix.map_mul, C.HH]; exact Matrix.map_zero _ (map_zero f)
  · rw [← Matrix.map_mul, C.Hj]; exact Matrix.map_zero _ (map_zero f)
  · rw [← Matrix.map_mul, C.rH]; exact Matrix.map_zero _ (map_zero f)
  · rw [← Matrix.map_mul, C.dj]; exact Matrix.map_zero _ (map_zero f)
  · rw [← Matrix.map_mul, C.rd]; exact Matrix.map_zero _ (map_zero f)

/-- the perturbed operator -/
def pert (H x : Matrix α α W) (j : Matrix α β W) (r : Matrix β α W) (N : ℕ) : Matrix β β W :=
  r * x * (∑ i ∈ Finset.range N, (-(H * x)) ^ i) * j

theorem pert_map (H x : Matrix α α W) (j : Matrix α β W) (r : Matrix β α W) (N : ℕ) :
    (pert H x j r N).map f = pert (H.map f) (x.map f) (j.map f) (r.map f) N := by
  have : (∑ i ∈ Finset.range N, (-(H * x)) ^ i).map f =
      ∑ i ∈ Finset.range N, (-(H.map f * x.map f)) ^ i := by
    change f.mapMatrix _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_neg, map_mul]; rfl
  rw [pert, pert, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, this]

theorem Ev_map (q : α → ℤ) : (Ev W q).map f = Ev V q := by
  ext a b; by_cases h : a = b
  · subst h; by_cases h : Even (q a) <;> simp [Ev, h]
  · simp [Ev, h]
theorem Od_map (q : α → ℤ) : (Od W q).map f = Od V q := by
  ext a b; by_cases h : a = b
  · subst h; by_cases h : Even (q a) <;> simp [Od, h]
  · simp [Od, h]

theorem dA_map (p : ℕ) (q : α → ℤ) (z : Matrix α α W) : (dA p q z).map f = dA p q (z.map f) := by
  rw [dA, dA, ← Ev_map f, ← Od_map f]
  change f.mapMatrix _ = f.mapMatrix _ * f.mapMatrix _ - f.mapMatrix _ ^ _ * f.mapMatrix _
  rw [map_sub, map_mul, map_mul, map_pow]
theorem dB_map (p : ℕ) (q : α → ℤ) (z : Matrix α α W) : (dB p q z).map f = dB p q (z.map f) := by
  rw [dB, dB, ← Ev_map f, ← Od_map f]
  change f.mapMatrix _ = f.mapMatrix _ ^ _ * f.mapMatrix _ - f.mapMatrix _ * f.mapMatrix _
  rw [map_sub, map_mul, map_mul, map_pow]

end Map

end CarlssonFour.Per
