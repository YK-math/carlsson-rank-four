module

public import CarlssonFour.Defs

@[expose] public section

/-! Matrix algebra for Section 2: support degrees, perturbation, torsion. -/

open Matrix

set_option linter.unusedSectionVars false

/-- normalise sums of products of rectangular matrices -/
macro "mring" : tactic => `(tactic| (simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul,
  Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
  Matrix.smul_mul, Matrix.mul_smul]; try abel))

namespace CarlssonFour.Per

universe u

/-- `M` has degree `e` for the gradings of rows and columns -/
def Deg {W : Type*} [Zero W] {α β : Type*} (q₁ : α → ℤ) (q₂ : β → ℤ) (e : ℤ) (M : Matrix α β W) :
    Prop := ∀ a b, M a b ≠ 0 → q₁ a = q₂ b + e

section Deg
variable {W : Type*} [CommRing W] {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] {q₁ : α → ℤ} {q₂ : β → ℤ} {q₃ : γ → ℤ}

theorem Deg.mul {e f g : ℤ} {M : Matrix α β W} {N : Matrix β γ W} (hM : Deg q₁ q₂ e M)
    (hN : Deg q₂ q₃ f N) (hg : e + f = g) : Deg q₁ q₃ g (M * N) := by
  intro a b h
  rw [Matrix.mul_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM a c (left_ne_zero_of_mul hc)
  have h2 := hN c b (right_ne_zero_of_mul hc)
  omega

theorem Deg.add {e : ℤ} {M N : Matrix α β W} (hM : Deg q₁ q₂ e M)
    (hN : Deg q₁ q₂ e N) : Deg q₁ q₂ e (M + N) := by
  intro a b h
  by_contra h'
  exact h (by rw [Matrix.add_apply, not_not.1 (mt (hM a b) h'), not_not.1 (mt (hN a b) h'),
    add_zero])

theorem Deg.neg {e : ℤ} {M : Matrix α β W} (hM : Deg q₁ q₂ e M) : Deg q₁ q₂ e (-M) := by
  intro a b h
  exact hM a b (by simpa using h)

theorem Deg.sub {e : ℤ} {M N : Matrix α β W} (hM : Deg q₁ q₂ e M)
    (hN : Deg q₁ q₂ e N) : Deg q₁ q₂ e (M - N) := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

theorem Deg.smul {e : ℤ} {M : Matrix α β W} (hM : Deg q₁ q₂ e M) (c : W) :
    Deg q₁ q₂ e (c • M) := by
  intro a b h
  exact hM a b (right_ne_zero_of_mul (by simpa using h))

theorem Deg.sum {e : ℤ} {κ : Type*} (s : Finset κ) {M : κ → Matrix α β W}
    (hM : ∀ i ∈ s, Deg q₁ q₂ e (M i)) : Deg q₁ q₂ e (∑ i ∈ s, M i) := by
  intro a b h
  rw [Matrix.sum_apply] at h
  obtain ⟨c, hc, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hM c hc a b hc'

theorem Deg.diag (f : α → W) : Deg q₁ q₁ 0 (diagonal f) := by
  intro a b h
  by_cases hab : a = b
  · subst hab; simp
  · exact absurd (diagonal_apply_ne _ hab) h

theorem Deg.one : Deg q₁ q₁ 0 (1 : Matrix α α W) := by
  rw [← diagonal_one]; exact Deg.diag _

theorem Deg.pow {e : ℤ} {M : Matrix α α W} (hM : Deg q₁ q₁ e M) (n : ℕ) :
    Deg q₁ q₁ (n * e) (M ^ n) := by
  induction n with
  | zero => simpa using Deg.one
  | succ n ih => rw [pow_succ]; exact ih.mul hM (by push_cast; ring)

theorem Deg.pow0 {M : Matrix α α W} (hM : Deg q₁ q₁ 0 M) (n : ℕ) :
    Deg q₁ q₁ 0 (M ^ n) := by simpa using hM.pow n

theorem Deg.map {V : Type*} [CommRing V] {e : ℤ} {M : Matrix α β W} (hM : Deg q₁ q₂ e M)
    (f : W →+* V) : Deg q₁ q₂ e (M.map f) := by
  intro a b h
  exact hM a b (fun h0 => h (by simp [h0]))

theorem Deg.pow_eq_zero {e : ℤ} (he : e = 1 ∨ e = -1) {M : Matrix α α W} (hM : Deg q₁ q₁ e M)
    {N : ℕ} (hN : ∀ a b, q₁ a - q₁ b < N) : M ^ N = 0 := by
  ext a b
  by_contra h
  have h1 := hM.pow N a b h
  have h2 := hN a b
  have h3 := hN b a
  rcases he with rfl | rfl <;> omega

end Deg

theorem exists_bound {α : Type*} [Finite α] (q : α → ℤ) : ∃ N : ℕ, ∀ a b, q a - q b < N := by
  cases nonempty_fintype α
  refine ⟨(∑ a, (q a).natAbs) * 2 + 1, fun a b => ?_⟩
  have h1 := Finset.single_le_sum (f := fun a => (q a).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a)
  have h2 := Finset.single_le_sum (f := fun a => (q a).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)
  omega

/-- contraction identities over a commutative ring -/
structure Ctr {W : Type*} [CommRing W] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (d H : Matrix α α W) (j : Matrix α β W) (r : Matrix β α W) :
    Prop where
  rj : r * j = 1
  hom : j * r = 1 - d * H - H * d
  HH : H * H = 0
  Hj : H * j = 0
  rH : r * H = 0
  dj : d * j = 0
  rd : r * d = 0

section Pert
variable {W : Type*} [CommRing W] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {d H : Matrix α α W} {j : Matrix α β W} {r : Matrix β α W}

theorem Ctr.HU (C : Ctr d H j r) {x U : Matrix α α W} (hU : (1 + H * x) * U = 1) :
    H * U = H := by
  have : H * ((1 + H * x) * U) = H * U := by
    rw [← mul_assoc, mul_add, mul_one, ← mul_assoc H H, C.HH, zero_mul, add_zero]
  rw [← this, hU, mul_one]

theorem U_eq {x U : Matrix α α W} (hU : (1 + H * x) * U = 1) :
    U * j = j - H * (x * (U * j)) := by
  have : (1 + H * x) * U * j = j := by rw [hU, Matrix.one_mul]
  rw [eq_sub_iff_add_eq, ← this]
  conv_lhs => rw [this]
  mring

theorem Ctr.push (C : Ctr d H j r) {x y U V : Matrix α α W} {w : W}
    (hw : (d + y) * (d + x) = w • 1) (dd : d * d = 0)
    (hU : (1 + H * x) * U = 1) (hV : V * (1 + H * y) = 1) :
    (d + x) * (U * j) = (V * j) * (r * x * U * j) := by
  have key : (1 + H * y) * ((d + x) * (U * j)) = j * (r * x * U * j) := by
    have e1 : H * y * (d + x) = w • H - H * d * x := by
      have : H * ((d + y) * (d + x)) = w • H := by rw [hw]; simp
      rw [← this, add_mul d y, mul_add d, dd]
      noncomm_ring
    have e2 : H * (U * j) = 0 := by rw [← Matrix.mul_assoc, C.HU hU, C.Hj]
    have e3 : d * (U * j) = - (d * (H * (x * (U * j)))) := by
      conv_lhs => rw [U_eq (j := j) hU, Matrix.mul_sub, C.dj, zero_sub]
    calc (1 + H * y) * ((d + x) * (U * j))
        = d * (U * j) + x * (U * j) + (H * y * (d + x)) * (U * j) := by mring
      _ = (1 - d * H - H * d) * (x * (U * j)) + w • (H * (U * j)) := by
          rw [e1, e3]; mring
      _ = j * (r * x * U * j) := by
          rw [e2, smul_zero, add_zero, ← C.hom]; mring
  calc (d + x) * (U * j) = (V * (1 + H * y)) * ((d + x) * (U * j)) := by rw [hV, Matrix.one_mul]
    _ = V * ((1 + H * y) * ((d + x) * (U * j))) := by rw [Matrix.mul_assoc]
    _ = _ := by rw [key]; simp only [Matrix.mul_assoc]

theorem Ctr.swap {d H : Matrix α α W} {j : Matrix α β W} {r : Matrix β α W}
    (C : Ctr d H j r) : Ctr dᵀ Hᵀ rᵀ jᵀ where
  rj := by rw [← transpose_mul, C.rj, transpose_one]
  hom := by
    rw [← transpose_mul, C.hom, ← transpose_mul, ← transpose_mul, transpose_sub, transpose_sub,
      transpose_one]; abel
  HH := by rw [← transpose_mul, C.HH, transpose_zero]
  Hj := by rw [← transpose_mul, C.rH, transpose_zero]
  rH := by rw [← transpose_mul, C.Hj, transpose_zero]
  dj := by rw [← transpose_mul, C.rd, transpose_zero]
  rd := by rw [← transpose_mul, C.dj, transpose_zero]

theorem inv_left {x U : Matrix α α W} (hU : (1 + H * x) * U = 1) :
    (1 + x * H) * (1 - x * U * H) = 1 := by
  have : (1 + x * H) * (1 - x * U * H) = 1 + x * H - x * ((1 + H * x) * U) * H := by noncomm_ring
  rw [this, hU]; noncomm_ring

/-- `V` left/right inverse; the pairing `r' j' = 1` -/
theorem Ctr.pair (C : Ctr d H j r) {x U V y : Matrix α α W}
    (hV : (1 + H * y) * V = 1) :
    (r * (1 - x * U * H)) * (V * j) = 1 := by
  have h1 : V * j = j - H * (y * (V * j)) := U_eq hV
  have h2 : H * (V * j) = 0 := by rw [← Matrix.mul_assoc, C.HU hV, C.Hj]
  calc (r * (1 - x * U * H)) * (V * j) = r * (V * j) - r * x * U * (H * (V * j)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h2, Matrix.mul_zero, sub_zero, h1, Matrix.mul_sub, C.rj, ← Matrix.mul_assoc, C.rH,
          Matrix.zero_mul, sub_zero]

/-- the perturbed pair is a factorisation of `w` -/
theorem Ctr.fact (C : Ctr d H j r) {x y U V : Matrix α α W} {w : W}
    (hyx : (d + y) * (d + x) = w • 1) (hxy : (d + x) * (d + y) = w • 1) (dd : d * d = 0)
    (hU : (1 + H * x) * U = 1) (hV : (1 + H * y) * V = 1) :
    (r * y * V * j) * (r * x * U * j) = w • 1 := by
  have hU' := mul_eq_one_comm.1 hU
  have hV' := mul_eq_one_comm.1 hV
  have a1 := C.push hyx dd hU hV'
  have a2 := C.push hxy dd hV hU'
  have p1 := C.pair (x := y) (U := V) hU
  have : (U * j) * ((r * y * V * j) * (r * x * U * j)) = w • (U * j) := by
    rw [← Matrix.mul_assoc, ← a2, Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, hyx,
      Matrix.smul_mul, Matrix.one_mul]
  have h2 := congrArg (fun M => (r * (1 - y * V * H)) * M) this
  simpa only [← Matrix.mul_assoc _ (U * j), p1, Matrix.one_mul, Matrix.mul_smul] using h2

/-- the projection side is a chain map -/
theorem Ctr.pull (C : Ctr d H j r) {x y U V : Matrix α α W} {w : W}
    (hw : (d + x) * (d + y) = w • 1) (dd : d * d = 0)
    (hU : (1 + H * x) * U = 1) (hV : (1 + H * y) * V = 1) :
    (r * (1 - x * U * H)) * (d + x) = (r * x * U * j) * (r * (1 - y * V * H)) := by
  have iU := inv_left hU
  have iV := inv_left hV
  have h := C.swap.push (x := xᵀ) (y := yᵀ) (U := (1 - x * U * H)ᵀ) (V := (1 - y * V * H)ᵀ)
    (w := w) (by rw [← transpose_add, ← transpose_add, ← transpose_mul, hw]; simp)
    (by rw [← transpose_mul, dd, transpose_zero])
    (by
      have := congrArg transpose (mul_eq_one_comm.1 iU)
      rwa [transpose_mul, transpose_one, transpose_add, transpose_one, transpose_mul] at this)
    (by
      have := congrArg transpose iV
      rwa [transpose_mul, transpose_one, transpose_add, transpose_one, transpose_mul] at this)
  have h' := congrArg transpose h
  simp only [transpose_mul, transpose_add, transpose_transpose] at h'
  rw [h']
  have : (1 - x * U * H) * x = x * U := by
    have e : x * ((1 + H * x) * U) = x := by rw [hU, mul_one]
    have e' : U * (1 + H * x) = 1 := mul_eq_one_comm.1 hU
    have : (1 - x * U * H) * x = x - x * (U * (1 + H * x)) + x * U := by noncomm_ring
    rw [this, e']; simp
  have h3 : r * ((1 - x * U * H) * (x * j)) = r * x * U * j := by
    rw [← Matrix.mul_assoc _ x j, this]; simp only [Matrix.mul_assoc]
  rw [h3]

/-- transport of a null-homotopy -/
theorem Ctr.tors (C : Ctr d H j r) {x y U V : Matrix α α W} {a : W}
    (hyx : (d + y) * (d + x) = (0 : W) • 1)
    (dd : d * d = 0)
    (hU : (1 + H * x) * U = 1) (hV : (1 + H * y) * V = 1) {s t : Matrix α α W}
    (hst : (d + y) * s + t * (d + x) = a • 1) :
    ∃ G G' : Matrix β β W, (r * y * V * j) * G + G' * (r * x * U * j) = a • 1 := by
  refine ⟨(r * (1 - x * U * H)) * s * (U * j), (r * (1 - y * V * H)) * t * (V * j), ?_⟩
  have h1 := C.pull hyx dd hV hU
  have h2 := C.push hyx dd hU (mul_eq_one_comm.1 hV)
  have p1 := C.pair (x := y) (U := V) hU
  calc _ = ((r * y * V * j) * (r * (1 - x * U * H))) * s * (U * j)
        + (r * (1 - y * V * H)) * t * ((V * j) * (r * x * U * j)) := by
          simp only [Matrix.mul_assoc]
    _ = (r * (1 - y * V * H)) * ((d + y) * s + t * (d + x)) * (U * j) := by
          rw [← h1, ← h2]; simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    _ = a • 1 := by
          rw [hst, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, p1]

end Pert

section Nil
variable {A : Type*} [Ring A]

theorem geom_inv {x : A} {N : ℕ} (h : x ^ N = 0) :
    (1 + x) * ∑ i ∈ Finset.range N, (-x) ^ i = 1 := by
  have := mul_neg_geom_sum (-x) N
  rw [neg_pow, h, mul_zero, sub_zero, sub_neg_eq_add] at this
  exact this

/-- from a horizontal homotopy to a total homotopy -/
theorem tot_tors {D D' t t' a ν ν' : A} {M : ℕ} (hDD : D * D' = 0) (hDD' : D' * D = 0)
    (ha : ∀ b, a * b = b * a)
    (h : D' * t + t' * D = a + ν) (h' : D * t' + t * D' = a + ν') (hν : ν ^ M = 0)
    (hν' : ν' ^ M = 0) :
    ∃ s s', D' * s + s' * D = a ^ M ∧ D * s' + s * D' = a ^ M := by
  have c1 : D * ν = ν' * D := by
    have e1 : D * (a + ν) = (a + ν') * D := by
      rw [← h, ← h', mul_add, add_mul, ← mul_assoc, hDD, mul_assoc t, hDD']; simp [mul_assoc]
    rw [mul_add, add_mul, ha] at e1; exact add_left_cancel e1
  have c2 : D' * ν' = ν * D' := by
    have e1 : D' * (a + ν') = (a + ν) * D' := by
      rw [← h, ← h', mul_add, add_mul, ← mul_assoc, hDD', mul_assoc t', hDD]; simp [mul_assoc]
    rw [mul_add, add_mul, ha] at e1; exact add_left_cancel e1
  have pw : ∀ {D ν ν' : A}, D * ν = ν' * D → ∀ i, D * (-ν) ^ i = (-ν') ^ i * D := by
    intro D ν ν' hc i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_neg, hc, pow_succ]; noncomm_ring
  let Q : A → A := fun ν => ∑ i ∈ Finset.range M, a ^ i * (-ν) ^ (M - 1 - i)
  have hap : ∀ i b, a ^ i * b = b * a ^ i := fun i b => (Commute.pow_left (ha b) i)
  have q1 : ∀ {D ν ν' : A}, D * ν = ν' * D → D * Q ν = Q ν' * D := by
    intro D ν ν' hc
    simp only [Q, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← hap, mul_assoc, pw hc, mul_assoc]
  have q2 : ∀ {ν : A}, ν ^ M = 0 → (a + ν) * Q ν = a ^ M := by
    intro ν hn
    have := (show Commute a (-ν) from ha _).mul_geom_sum₂ M
    rw [neg_pow, hn, mul_zero, sub_zero, sub_neg_eq_add] at this
    exact this
  refine ⟨t * Q ν, t' * Q ν', ?_, ?_⟩
  · rw [mul_assoc t', ← q1 c1, ← q2 hν, ← h, add_mul]; simp only [mul_assoc]
  · rw [mul_assoc t, ← q1 c2, ← q2 hν', ← h', add_mul]; simp only [mul_assoc]

end Nil

end CarlssonFour.Per
