module

public import CarlssonFour.PeriodAux4
public import CarlssonFour.PeriodAux5

@[expose] public section

/-! Assembly. -/

open Matrix

set_option linter.unusedSectionVars false

namespace CarlssonFour.Per

universe u
variable {k : Type u} [Field k] {p : ℕ}

/-- shift of the grading -/
def shift (X : FinData k p) (c : ℤ) : FinData k p :=
  { X with
    q := fun a => X.q a + c
    d_deg := fun a b h => by have := X.d_deg a b h; omega
    y_deg := fun c' a b h => by have := X.y_deg c' a b h; omega
    t_deg := fun c' a b h => by have := X.t_deg c' a b h; omega
    card_dvd := fun r => by
      convert X.card_dvd (r - c) using 3
      constructor <;> intro h <;> omega }

/-- shift of a contraction -/
def Con.shift {X : FinData k p} {m : ℕ} (C : Con X m) (c : ℤ) : Con (shift X c) m where
  H := C.H
  j := C.j
  r := C.r
  q' := fun i => C.q' i + c
  ctr := C.ctr
  dH := fun a b h => by have := C.dH a b h; simp only [Per.shift]; omega
  dj := fun a b h => by have := C.dj a b h; simp only [Per.shift]; omega
  dr := fun a b h => by have := C.dr a b h; simp only [Per.shift]; omega
  mono := fun a b h => by have := C.mono h; dsimp only; omega
  up := C.up

section Gen
variable {X : FinData k p} {m : ℕ} (C : Con X m) {W : Type u} [CommRing W] (f : k →+* W)
  {z : Matrix X.ι X.ι W} {N : ℕ}

/-- the perturbed operators -/
noncomputable def oA (C : Con X m) (f : k →+* W) (z : Matrix X.ι X.ι W) (N : ℕ) :=
  pert (C.H.map f) (dA p X.q z) (C.j.map f) (C.r.map f) N
/-- the perturbed operators -/
noncomputable def oB (C : Con X m) (f : k →+* W) (z : Matrix X.ι X.ι W) (N : ℕ) :=
  pert (C.H.map f) (dB p X.q z) (C.j.map f) (C.r.map f) N

theorem hdW : Deg X.q X.q 1 (X.d.map f) := (show Deg X.q X.q 1 X.d from X.d_deg).map f

theorem ddW : X.d.map f * X.d.map f = 0 := by
  rw [← Matrix.map_mul, X.d_sq]; exact Matrix.map_zero _ (map_zero f)

theorem Uinv (hN : ∀ a b, X.q a - X.q b < N) {x : Matrix X.ι X.ι W} (hx : Deg X.q X.q 0 x) :
    (1 + C.H.map f * x) * ∑ i ∈ Finset.range N, (-(C.H.map f * x)) ^ i = 1 :=
  geom_inv (Deg.pow_eq_zero (Or.inr rfl) ((C.dH.map f).mul hx (add_zero (-1))) hN)

theorem oAB (hp : 1 ≤ p) (hN : ∀ a b, X.q a - X.q b < N) (hz : Deg X.q X.q 0 z)
    (dz : X.d.map f * z = z * X.d.map f) {w : W} (hw : z ^ p = w • 1) :
    oA C f z N * oB C f z N = w • 1 ∧ oB C f z N * oA C f z N = w • 1 := by
  obtain ⟨h1, h2⟩ := dAB hp hz (hdW f) (ddW f) dz hw
  exact ⟨(C.ctr.map f).fact h1 h2 (ddW f) (Uinv C f hN (deg_dB hz)) (Uinv C f hN (deg_dA hz)),
    (C.ctr.map f).fact h2 h1 (ddW f) (Uinv C f hN (deg_dA hz)) (Uinv C f hN (deg_dB hz))⟩

theorem oTors (hp : p.Prime) (hp3 : 3 ≤ p) (h0 : (p : W) = 0) (hN : ∀ a b, X.q a - X.q b < N)
    (hz : Deg X.q X.q 0 z)
    (dz : X.d.map f * z = z * X.d.map f) (hw : z ^ p = 0) {t : Matrix X.ι X.ι W}
    (ht : Deg X.q X.q 0 t) {x : W} (hx : t * z - z * t = x • 1) :
    ∃ M : ℕ, (∃ G G', oB C f z N * G + G' * oA C f z N = (x ^ M) • 1) ∧
      ∃ G G', oA C f z N * G + G' * oB C f z N = (x ^ M) • 1 := by
  obtain ⟨M, s, s', h1, h2⟩ := dAB_tors hp hp3 h0 hz (hdW f) (ddW f) dz hw ht hx
  obtain ⟨h3, h4⟩ := dAB (w := (0 : W)) hp.one_le hz (hdW f) (ddW f) dz (by simpa using hw)
  exact ⟨M, (C.ctr.map f).tors h4 (ddW f) (Uinv C f hN (deg_dA hz)) (Uinv C f hN (deg_dB hz)) h1,
    (C.ctr.map f).tors h3 (ddW f) (Uinv C f hN (deg_dB hz)) (Uinv C f hN (deg_dA hz)) h2⟩

/-- powers of `z` compress to powers -/
theorem comp_pow (dz : X.d.map f * z = z * X.d.map f) (n : ℕ) :
    C.r.map f * z ^ n * C.j.map f = (C.r.map f * z * C.j.map f) ^ n := by
  have c := C.ctr.map f
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, c.rj]
  | succ n ih =>
    have e1 : C.r.map f * (z ^ n * (X.d.map f * (C.H.map f * (z * C.j.map f)))) = 0 := by
      have : z ^ n * X.d.map f = X.d.map f * z ^ n :=
        ((show Commute (X.d.map f) z from dz).pow_right n).symm
      rw [← Matrix.mul_assoc (z ^ n), this, Matrix.mul_assoc, ← Matrix.mul_assoc (C.r.map f), c.rd,
        Matrix.zero_mul]
    have e2 : X.d.map f * (z * C.j.map f) = 0 := by
      rw [← Matrix.mul_assoc, dz, Matrix.mul_assoc, c.dj, Matrix.mul_zero]
    rw [pow_succ (C.r.map f * z * C.j.map f), ← ih]
    calc C.r.map f * z ^ (n + 1) * C.j.map f
        = C.r.map f * z ^ n * (1 - X.d.map f * C.H.map f - C.H.map f * X.d.map f)
          * (z * C.j.map f) := by
          rw [pow_succ]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, e1, e2, Matrix.mul_zero,
            Matrix.one_mul, sub_zero]
      _ = _ := by rw [← c.hom]; simp only [Matrix.mul_assoc]

theorem comp_tri {x : Matrix X.ι X.ι W} (hx : Deg X.q X.q 0 x)
    (hN : ∀ a b, X.q a - X.q b < N) {a b : Fin m} (hab : b ≤ a) :
    pert (C.H.map f) x (C.j.map f) (C.r.map f) N a b = (C.r.map f * x * C.j.map f) a b := by
  set U := ∑ i ∈ Finset.range N, (-(C.H.map f * x)) ^ i with hU
  have h1 : (1 + C.H.map f * x) * U = 1 := Uinv C f hN hx
  have h2 : DegLe X.q X.q 0 U := DegLe.geom ((C.dH.map f).mul hx (add_zero (-1))) N
  have h3 : pert (C.H.map f) x (C.j.map f) (C.r.map f) N =
      C.r.map f * x * C.j.map f
        - C.r.map f * x * (C.H.map f * x * U) * C.j.map f := by
    have : U = 1 - C.H.map f * x * U := by
      rw [eq_sub_iff_add_eq, ← h1, add_mul, one_mul]
    rw [pert, ← hU]
    conv_lhs => rw [this]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [h3, Matrix.sub_apply]
  have h4 : (C.r.map f * x * (C.H.map f * x * U) * C.j.map f) a b = 0 := by
    by_contra h
    have := ((((C.dr.map f).mul hx (add_zero 0)).le.mul
      ((((C.dH.map f).mul hx (add_zero (-1))).le).mul h2)).mul (C.dj.map f).le) a b h
    have := C.mono hab
    omega
  rw [h4, sub_zero]

theorem comp_dA (a b : Fin m) (dz : X.d.map f * z = z * X.d.map f) :
    (C.r.map f * dA p X.q z * C.j.map f) a b = if Even (C.q' b)
      then (C.r.map f * z * C.j.map f) a b else
        - ((C.r.map f * z * C.j.map f) ^ (p - 1)) a b := by
  obtain ⟨e1, e2⟩ := (C.dj.map f).ev.1 (by simp)
  have : C.r.map f * dA p X.q z * C.j.map f = (C.r.map f * z * C.j.map f) * Ev W C.q'
      - (C.r.map f * z ^ (p - 1) * C.j.map f) * Od W C.q' := by
    rw [dA, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, e1, e2]
  rw [this, comp_pow C f dz, Matrix.sub_apply, Ev, Od, mul_diagonal, mul_diagonal]
  split_ifs <;> simp

theorem comp_dB (a b : Fin m) (dz : X.d.map f * z = z * X.d.map f) :
    (C.r.map f * dB p X.q z * C.j.map f) a b = if Even (C.q' b)
      then ((C.r.map f * z * C.j.map f) ^ (p - 1)) a b else
        - (C.r.map f * z * C.j.map f) a b := by
  obtain ⟨e1, e2⟩ := (C.dj.map f).ev.1 (by simp)
  have : C.r.map f * dB p X.q z * C.j.map f = (C.r.map f * z ^ (p - 1) * C.j.map f) * Ev W C.q'
      - (C.r.map f * z * C.j.map f) * Od W C.q' := by
    rw [dB, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, e1, e2]
  rw [this, comp_pow C f dz, Matrix.sub_apply, Ev, Od, mul_diagonal, mul_diagonal]
  split_ifs <;> simp

end Gen

/-- the weight function -/
def wt (p : ℕ) (m : ℤ) : ℤ := p * (m / 2) + m % 2

/-- weights of basis vectors -/
def om (p : ℕ) {α : Type*} (q : α → ℤ) (i : ℤ) (a : α) : ℤ := - wt p (i - q a)

theorem om_per {α : Type*} (q : α → ℤ) (i a) : om p q (i + 2) a = om p q i a - p := by
  simp only [om, wt]
  rw [show i + 2 - q a = (i - q a) + 1 * 2 by ring, Int.add_mul_ediv_right _ _ (by norm_num),
    Int.add_mul_emod_self_right]
  ring

theorem wt_even {n : ℤ} (h : Even n) : wt p (n + 1) = wt p n + 1 := by
  obtain ⟨c, rfl⟩ := h
  simp only [wt]
  rw [show (c + c + 1) / 2 = c by omega, show (c + c) / 2 = c by omega,
    show (c + c + 1) % 2 = 1 by omega, show (c + c) % 2 = 0 by omega]; ring

theorem wt_odd {n : ℤ} (h : ¬ Even n) : wt p (n + 1) = wt p n + (p - 1) := by
  obtain ⟨c, rfl⟩ := Int.not_even_iff_odd.1 h
  simp only [wt]
  rw [show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) / 2 = c by omega,
    show (2 * c + 1 + 1) % 2 = 0 by omega, show (2 * c + 1) % 2 = 1 by omega]; ring

theorem wt_mono (hp : 3 ≤ p) : StrictMono (wt p) := by
  apply strictMono_int_of_lt_succ
  intro n
  by_cases h : Even n
  · rw [wt_even h]; omega
  · rw [wt_odd h]; omega

section Z
variable (X : FinData k p)

/-- `Σ c_j y_j` -/
noncomputable def z0 : Matrix X.ι X.ι (S k) :=
  ∑ c, (MvPolynomial.X c : S k) • (X.y c).map MvPolynomial.C

/-- `Z + Σ c_j y_j` -/
noncomputable def zP : Matrix X.ι X.ι (Polynomial (S k)) :=
  (Polynomial.X : Polynomial (S k)) • 1 +
    ∑ c, (Polynomial.C (MvPolynomial.X c) : Polynomial (S k)) •
      (X.y c).map (algebraMap k (Polynomial (S k)))

theorem hy0 (c) : Deg X.q X.q 0 (X.y c) := fun a b h => by simpa using X.y_deg c a b h
theorem ht0 (c) : Deg X.q X.q 0 (X.t c) := fun a b h => by simpa using X.t_deg c a b h

theorem deg_z0 : Deg X.q X.q 0 (z0 X) :=
  Deg.sum _ fun c _ => ((hy0 X c).map (MvPolynomial.C : k →+* S k)).smul _

theorem deg_zP : Deg X.q X.q 0 (zP X) :=
  (Deg.one.smul _).add (Deg.sum _ fun c _ => ((hy0 X c).map _).smul _)

theorem mm_map {W : Type*} [CommRing W] (f : k →+* W) (M N : Matrix X.ι X.ι k) (h : M * N = N * M) :
    M.map f * N.map f = N.map f * M.map f := by
  rw [← Matrix.map_mul, h, Matrix.map_mul]

theorem dz0 : X.d.map MvPolynomial.C * z0 X = z0 X * X.d.map MvPolynomial.C := by
  rw [z0, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mm_map X _ _ _ (X.y_d c)]

theorem dzP : X.d.map (algebraMap k (Polynomial (S k))) * zP X =
    zP X * X.d.map (algebraMap k (Polynomial (S k))) := by
  rw [zP, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) (by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]) ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mm_map X _ _ _ (X.y_d c)]

theorem sum_pow [CharP k p] (hp : p.Prime) {W : Type*} [CommRing W] (f : k →+* W) (g : Fin 4 → W) :
    (∑ c, g c • (X.y c).map f) ^ p = 0 := by
  have h0 : (p : W) = 0 := by rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  refine frob_sum hp (by rw [← diagonal_natCast, h0]; simp) _ _ (fun i j => ?_) (fun i => ?_)
  · exact ((show Commute _ _ from mm_map X f _ _ (X.y_comm i j)).smul_left _).smul_right _
  · have : ((X.y i).map f) ^ p = 0 := by
      change (f.mapMatrix (X.y i)) ^ p = 0
      rw [← map_pow, X.y_pow, map_zero]
    rw [smul_pow, this, smul_zero]

theorem z0_pow [CharP k p] (hp : p.Prime) : z0 X ^ p = 0 := sum_pow X hp _ _

theorem zP_pow [CharP k p] (hp : p.Prime) : zP X ^ p = (Polynomial.X ^ p : Polynomial (S k)) • 1 := by
  have h0 : (p : Polynomial (S k)) = 0 := by
    rw [← map_natCast (algebraMap k (Polynomial (S k))), CharP.cast_eq_zero, map_zero]
  rw [zP, frob hp (by rw [← diagonal_natCast, h0]; simp) ((Commute.one_left _).smul_left _),
    sum_pow X hp, add_zero, smul_pow, one_pow]

theorem t_z0 (c : Fin 4) : (X.t c).map MvPolynomial.C * z0 X - z0 X * (X.t c).map MvPolynomial.C =
    (MvPolynomial.X c : S k) • 1 := by
  rw [z0, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    have := congrArg (MvPolynomial.C : k →+* S k).mapMatrix (X.t_y c)
    rw [map_sub, map_one] at this
    exact this
  · intro c' _ h
    rw [Matrix.mul_smul, Matrix.smul_mul, mm_map X _ _ _ (X.t_y_ne c c' h.symm), sub_self]
  · simp

theorem zP_map : (zP X).map (Polynomial.evalRingHom (0 : S k)) = z0 X := by
  ext a b
  have h : ∀ c, Polynomial.evalRingHom (0 : S k) (algebraMap k (Polynomial (S k)) (X.y c a b)) =
      MvPolynomial.C (X.y c a b) := fun c => Polynomial.eval_C
  have h' : ∀ g : S k, Polynomial.evalRingHom (0 : S k) (Polynomial.C g) = g :=
    fun g => Polynomial.eval_C
  have h'' : Polynomial.evalRingHom (0 : S k) Polynomial.X = 0 := Polynomial.eval_X
  simp only [zP, z0, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, map_add, map_sum, map_mul, h, h', h'', zero_mul, zero_add]

theorem eh_zP : EH 1 (zP X) := by
  classical
  intro a b
  rw [zP, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine HP.add ?_ (HP.sum _ fun c _ => ?_)
  · by_cases h : a = b
    · subst h; rw [one_apply_eq, mul_one]; exact HP.X
    · rw [one_apply_ne h, mul_zero]; exact HP.zero _
  · exact (HP.CX c).mul (HP.cst (X.y c a b))

theorem im_z0 : IM (mm k) (z0 X) := by
  intro a b
  rw [z0, Matrix.sum_apply]
  exact Ideal.sum_mem _ fun c _ => (mm k).mul_mem_right _ (Ideal.subset_span ⟨c, rfl⟩)

variable {X}

theorem mh_dA (hp : 1 ≤ p) : MH (om p X.q 1) (om p X.q 0) (dA p X.q (zP X)) := by
  intro a b
  by_cases h0 : dA p X.q (zP X) a b = 0
  · rw [h0]; exact HP.zero _
  have h := deg_dA (p := p) (deg_zP X) a b h0
  rw [add_zero] at h
  have h1 := eh_zP X a b
  have h2 := (eh_zP X).pow (p - 1) a b
  rw [dA, Matrix.sub_apply, Ev, Od, mul_diagonal, mul_diagonal]
  have e : om p X.q 0 b - om p X.q 1 a = wt p (-X.q b + 1) - wt p (-X.q b) := by
    simp only [om, h]; rw [show 1 - X.q b = -X.q b + 1 by ring, zero_sub]; ring
  by_cases hb : Even (X.q b)
  · rw [e, wt_even (by simpa using hb)]
    simpa [hb] using h1
  · rw [e, wt_odd (by simpa using hb)]
    have : ((p - 1 : ℕ) : ℤ) * 1 = wt p (-X.q b) + (p - 1) - wt p (-X.q b) := by omega
    rw [this] at h2
    simpa [hb] using h2.neg

theorem mh_dB (hp : 1 ≤ p) : MH (om p X.q 0) (om p X.q (-1)) (dB p X.q (zP X)) := by
  intro a b
  by_cases h0 : dB p X.q (zP X) a b = 0
  · rw [h0]; exact HP.zero _
  have h := deg_dB (p := p) (deg_zP X) a b h0
  rw [add_zero] at h
  have h1 := eh_zP X a b
  have h2 := (eh_zP X).pow (p - 1) a b
  rw [dB, Matrix.sub_apply, Ev, Od, mul_diagonal, mul_diagonal]
  have e : om p X.q (-1) b - om p X.q 0 a = wt p ((-1 - X.q b) + 1) - wt p (-1 - X.q b) := by
    simp only [om, h]; rw [show 0 - X.q b = -1 - X.q b + 1 by ring]; ring
  by_cases hb : Even (X.q b)
  · rw [e, wt_odd (by rw [Int.even_sub]; simp [hb])]
    have : ((p - 1 : ℕ) : ℤ) * 1 = wt p (-1 - X.q b) + (p - 1) - wt p (-1 - X.q b) := by omega
    rw [this] at h2
    simpa [hb] using h2
  · rw [e, wt_even (by rw [Int.even_sub]; simp [hb])]
    simpa [hb] using h1.neg

theorem mh_pert {m : ℕ} (C : Con X m) (N : ℕ) (i : ℤ) {x : Matrix X.ι X.ι (Polynomial (S k))}
    (hx : MH (om p X.q (i + 1)) (om p X.q i) x) :
    MH (om p C.q' (i + 1)) (om p C.q' i) (pert (C.H.map (algebraMap k (Polynomial (S k)))) x
      (C.j.map (algebraMap k (Polynomial (S k)))) (C.r.map (algebraMap k (Polynomial (S k)))) N) := by
  have h1 : MH (om p X.q i) (om p X.q (i + 1)) (C.H.map (algebraMap k (Polynomial (S k)))) :=
    MH.cst fun a b h => by
      have := C.dH a b h
      simp only [om]; rw [show i + 1 - X.q b = i - X.q a by omega]
  have h2 : MH (om p X.q i) (om p C.q' i) (C.j.map (algebraMap k (Polynomial (S k)))) :=
    MH.cst fun a b h => by
      have := C.dj a b h
      simp only [om]; rw [show X.q a = C.q' b by omega]
  have h3 : MH (om p C.q' (i + 1)) (om p X.q (i + 1)) (C.r.map (algebraMap k (Polynomial (S k)))) :=
    MH.cst fun a b h => by
      have := C.dr a b h
      simp only [om]; rw [show X.q b = C.q' a by omega]
  exact ((h3.mul hx).mul (MH.sum _ fun l _ => (h1.mul hx).neg.pow l)).mul h2

end Z

theorem main [CharP k p] (hp : p.Prime) (hp3 : 3 ≤ p) {X : FinData k p} {n : ℕ} (C : Con X (2 * n))
    (h0 : ∀ i : Fin (2 * n), (i : ℕ) = 0 → Even (C.q' i))
    (hb : (Finset.univ.filter fun i => Even (C.q' i)).card = n) : Nonempty (PerSys k p n) := by
  obtain ⟨N, hN⟩ := exists_bound X.q
  set f := algebraMap k (Polynomial (S k)) with hf
  set A := oA C f (zP X) N with hA
  set B := oB C f (zP X) N with hB
  obtain ⟨AB, BA⟩ := oAB C f hp.one_le hN (deg_zP X) (dzP X) (zP_pow X hp)
  have e1 : ∀ {α β : Type} (M : Matrix α β k), (M.map f).map (Polynomial.evalRingHom (0 : S k)) =
      M.map (MvPolynomial.C : k →+* S k) := by
    intro α β M; ext a b : 1
    change Polynomial.eval 0 (Polynomial.C (MvPolynomial.C (M a b))) = MvPolynomial.C (M a b)
    exact Polynomial.eval_C
  have e0 : ∀ M : Matrix (Fin (2 * n)) (Fin (2 * n)) (Polynomial (S k)),
      (M.map fun g => g.coeff 0) = M.map (Polynomial.evalRingHom (0 : S k)) := by
    intro M; ext a b
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have eA : (A.map fun g => g.coeff 0) = oA C MvPolynomial.C (z0 X) N := by
    rw [e0, hA, oA, pert_map, dA_map, e1, e1, e1, zP_map]; rfl
  have eB : (B.map fun g => g.coeff 0) = oB C MvPolynomial.C (z0 X) N := by
    rw [e0, hB, oB, pert_map, dB_map, e1, e1, e1, zP_map]; rfl
  have iz : IM (mm k) (z0 X ^ (p - 1)) := by
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ]; exact (im_z0 X).mul_left _
  have iA : IM (mm k) (oA C MvPolynomial.C (z0 X) N) :=
    ((((im_z0 X).mul_right _).sub (iz.mul_right _)).mul_left _ |>.mul_right _).mul_right _
  have iB : IM (mm k) (oB C MvPolynomial.C (z0 X) N) :=
    (((iz.mul_right _).sub ((im_z0 X).mul_right _)).mul_left _ |>.mul_right _).mul_right _
  have hT : UT (Polynomial.X : Polynomial (S k)) (C.r.map f * zP X * C.j.map f) := by
    have h1 : C.r.map f * zP X * C.j.map f = (Polynomial.X : Polynomial (S k)) • 1 +
        ∑ c, (Polynomial.C (MvPolynomial.X c) : Polynomial (S k)) •
          (C.r * X.y c * C.j).map f := by
      rw [zP, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        (C.ctr.map f).rj, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul, Matrix.map_mul]
    have h2 : ∀ a b, b ≤ a → (∑ c, (Polynomial.C (MvPolynomial.X c) : Polynomial (S k)) •
          (C.r * X.y c * C.j).map f) a b = 0 := by
      intro a b hab
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Matrix.smul_apply, Matrix.map_apply, C.up c a b hab, map_zero, smul_zero]
    rw [h1]
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [Matrix.add_apply, h2 a b hab.le, Matrix.smul_apply, one_apply_ne hab.ne', smul_zero,
        add_zero]
    · rw [Matrix.add_apply, h2 a a le_rfl, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
        add_zero]
  have hT' := hT.pow (p - 1)
  have tA : ∀ {a b}, b ≤ a → A a b = _ := fun {a b} hab =>
    (comp_tri C f (deg_dA (p := p) (deg_zP X)) hN hab).trans (comp_dA C f a b (dzP X))
  have tB : ∀ {a b}, b ≤ a → B a b = _ := fun {a b} hab =>
    (comp_tri C f (deg_dB (p := p) (deg_zP X)) hN hab).trans (comp_dB C f a b (dzP X))
  have hMA : MH (om p C.q' 1) (om p C.q' 0) A := by
    have := mh_pert C N 0 (x := dA p X.q (zP X)) (by rw [zero_add]; exact mh_dA hp.one_le)
    rw [zero_add] at this; exact this
  have hMB : MH (om p C.q' 0) (om p C.q' (-1)) B := by
    have := mh_pert C N (-1) (x := dB p X.q (zP X)) (by rw [neg_add_cancel]; exact mh_dB hp.one_le)
    rw [neg_add_cancel] at this; exact this
  have tors : ∃ M : ℕ, ∀ r ∈ mm k ^ M,
    (∃ G G' : Matrix (Fin (2 * n)) (Fin (2 * n)) (S k),
      (B.map fun f => f.coeff 0) * G + G' * (A.map fun f => f.coeff 0) = r • 1) ∧
    (∃ G G' : Matrix (Fin (2 * n)) (Fin (2 * n)) (S k),
      (A.map fun f => f.coeff 0) * G + G' * (B.map fun f => f.coeff 0) = r • 1) := by
    rw [eA, eB]
    set A0 := oA C MvPolynomial.C (z0 X) N
    set B0 := oB C MvPolynomial.C (z0 X) N
    let J : Ideal (S k) :=
      { carrier := {r | (∃ G G', B0 * G + G' * A0 = r • 1) ∧ (∃ G G', A0 * G + G' * B0 = r • 1)}
        add_mem' := by
          rintro a b ⟨⟨G, G', h⟩, ⟨F, F', h'⟩⟩ ⟨⟨K, K', g⟩, ⟨L, L', g'⟩⟩
          refine ⟨⟨G + K, G' + K', ?_⟩, ⟨F + L, F' + L', ?_⟩⟩
          · rw [add_smul, ← h, ← g]; noncomm_ring
          · rw [add_smul, ← h', ← g']; noncomm_ring
        zero_mem' := ⟨⟨0, 0, by simp⟩, ⟨0, 0, by simp⟩⟩
        smul_mem' := by
          rintro c a ⟨⟨G, G', h⟩, ⟨F, F', h'⟩⟩
          refine ⟨⟨c • G, c • G', ?_⟩, ⟨c • F, c • F', ?_⟩⟩
          · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h, smul_smul, smul_eq_mul]
          · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h', smul_smul, smul_eq_mul] }
    have hp0 : (p : S k) = 0 := by
      rw [← map_natCast (MvPolynomial.C : k →+* S k), CharP.cast_eq_zero, map_zero]
    have hJ : mm k ≤ J.radical := by
      rw [mm, Ideal.span_le]
      rintro _ ⟨c, rfl⟩
      obtain ⟨M, hM⟩ := oTors C (MvPolynomial.C : k →+* S k) hp hp3 hp0 hN (deg_z0 X) (dz0 X)
        (z0_pow X hp) ((ht0 X c).map _) (t_z0 X c)
      exact ⟨M, hM⟩
    obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
      ⟨(Set.finite_range MvPolynomial.X).toFinset, by simp [mm, Ideal.span]⟩
    exact ⟨M, fun r hr => hM hr⟩
  refine ⟨{
    A := A, B := B, AB := AB, BA := BA, q := C.q', balanced := hb
    upA := ?_, upB := ?_, diagA := ?_, diagB := ?_
    memA := ?_, memB := ?_, tors := tors, even_zero := h0
    om := om p C.q', om_per := om_per _, om_lt := ?_, om_odd := ?_
    homA := ?_, homB := ?_, homB1 := ?_ }⟩
  · intro a b hab
    rw [tA hab.le, hT.1 a b hab, hT'.1 a b hab]; simp
  · intro a b hab
    rw [tB hab.le, hT.1 a b hab, hT'.1 a b hab]; simp
  · intro a
    rw [tA le_rfl, hT.2, hT'.2]
    by_cases h : Even (C.q' a)
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  · intro a
    rw [tB le_rfl, hT.2, hT'.2]
    by_cases h : Even (C.q' a)
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  · intro a b
    have := iA a b
    rwa [← eA] at this
  · intro a b
    have := iB a b
    rwa [← eB] at this
  · intro a b hab
    have := C.mono hab
    exact neg_lt_neg (wt_mono hp3 (by omega))
  · intro a ha
    simp only [om]
    have := wt_even (p := p) (n := -1 - C.q' a) (by rw [Int.even_sub]; simp [ha])
    rw [show 0 - C.q' a = -1 - C.q' a + 1 by ring, this]; ring
  · intro a b
    simpa using (hMA a b).isHomZ 0
  · intro a b
    simpa using (hMB a b).isHomZ 0
  · intro a b
    simpa using (hMB a b).isHomZ 1

end CarlssonFour.Per
