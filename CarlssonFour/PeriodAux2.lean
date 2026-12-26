module

public import CarlssonFour.PeriodAux1

@[expose] public section

/-! The horizontal operators. -/

open Matrix

set_option linter.unusedSectionVars false

namespace CarlssonFour.Per

section Ad
variable {A : Type*} [Ring A] {p : ℕ}

theorem choose_pred (hp : p.Prime) (h0 : (p : A) = 0) (i : ℕ) (hi : i < p) :
    ((p - 1).choose i : A) = (-1) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (p - 1).choose i + (p - 1).choose (i + 1) = p.choose (i + 1) := by
      conv_rhs => rw [← Nat.sub_add_cancel hp.one_le, Nat.choose_succ_succ]
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero i) hi
    have h2 : (((p - 1).choose i + (p - 1).choose (i + 1) : ℕ) : A) = 0 := by
      rw [h1, hc, Nat.cast_mul, h0, zero_mul]
    rw [Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ, mul_neg_one]; exact (neg_eq_of_add_eq_zero_right h2).symm

theorem ad_sum (hp : p.Prime) (h0 : (p : A) = 0) (z T : A) :
    ∑ i ∈ Finset.range p, z ^ i * T * z ^ (p - 1 - i) =
      ((LinearMap.mulLeft ℤ z + -LinearMap.mulRight ℤ z : Module.End ℤ A) ^ (p - 1)) T := by
  have hc : Commute (LinearMap.mulLeft ℤ z : Module.End ℤ A) (-LinearMap.mulRight ℤ z) := by
    refine Commute.neg_right ?_
    ext a; simp [mul_apply_eq_comp, mul_assoc]
  have hL : ∀ n a, ((LinearMap.mulLeft ℤ z : Module.End ℤ A) ^ n) a = z ^ n * a := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro a; rw [pow_succ, mul_apply_eq_comp, ih]; simp [pow_succ, mul_assoc]
  have hR : ∀ n a, ((LinearMap.mulRight ℤ z : Module.End ℤ A) ^ n) a = a * z ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro a; rw [pow_succ, mul_apply_eq_comp, ih]; simp [pow_succ', mul_assoc]
  have h0' : (p : Module.End ℤ A) = 0 := by
    ext a
    rw [natCast_apply_eq_smul, nsmul_eq_mul, h0]; simp
  rw [hc.add_pow, Nat.sub_add_cancel hp.one_le, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have hs := Nat.choose_symm (show i ≤ p - 1 by omega)
  rw [← hs, choose_pred hp h0' _ (by omega), neg_pow]
  have : ∀ n, (-1 : Module.End ℤ A) ^ n * (-1) ^ n = 1 := by
    intro n; rw [← pow_add, ← two_mul, pow_mul]; simp
  have cm : Commute ((LinearMap.mulRight ℤ z : Module.End ℤ A) ^ (p - 1 - i))
     ((-1) ^ (p - 1 - i)) := (Commute.neg_one_right _).pow_right _
  rw [mul_assoc, mul_assoc, mul_assoc, cm.eq, ← mul_assoc ((-1) ^ _), this, one_mul, mul_apply_eq_comp, hL, hR]

theorem ad_pow {z t x : A} (h : t * z - z * t = x) (hx : ∀ b, x * b = b * x) (m : ℕ) :
    ((LinearMap.mulLeft ℤ z + -LinearMap.mulRight ℤ z : Module.End ℤ A) ^ m) (t ^ m) =
      (-1) ^ m * (m.factorial : A) * x ^ m := by
  set D : Module.End ℤ A := LinearMap.mulLeft ℤ z + -LinearMap.mulRight ℤ z with hD
  have hDa : ∀ a, D a = z * a - a * z := by intro a; simp [hD, sub_eq_add_neg]
  have h1 : ∀ m : ℕ, D (t ^ m) = - ((m : A) * (x * t ^ (m - 1))) := by
    intro m
    induction m with
    | zero => simp [hDa]
    | succ m ih =>
      rw [hDa] at ih ⊢
      have : z * t ^ (m + 1) - t ^ (m + 1) * z = (z * t ^ m - t ^ m * z) * t + t ^ m * (z * t - t * z) := by
        rw [pow_succ]; noncomm_ring
      rw [this, ih, ← neg_sub, h]
      rcases m with _ | m
      · simp
      · have e : t ^ (m + 1) * x = x * t ^ (m + 1) := (hx _).symm
        simp only [Nat.add_sub_cancel, neg_mul, mul_neg, e, mul_assoc, ← pow_succ]
        push_cast; noncomm_ring
  have h2 : ∀ a, D (x * a) = x * D a := by
    intro a; rw [hDa, hDa, mul_sub, ← mul_assoc, ← hx z]; simp [mul_assoc]
  have h2' : ∀ (n : ℕ) a, D ((n : A) * a) = n * D a := by
    intro n a; rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have h3 : ∀ m a, (D ^ m) (x * a) = x * (D ^ m) a := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro a; rw [pow_succ, mul_apply_eq_comp, h2, ih]; rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, h1, map_neg, ← nsmul_eq_mul, map_nsmul, h3,
      Nat.add_sub_cancel, ih, nsmul_eq_mul, Nat.factorial_succ, pow_succ]
    have e1 : x * ((-1) ^ m * (m.factorial : A) * x ^ m) = (-1) ^ m * (m.factorial : A) * x ^ (m+1) := by
      rw [hx, mul_assoc, ← pow_succ]
    have e2 : ((m + 1 : ℕ) : A) * ((-1) ^ m * (m.factorial : A)) =
       (-1) ^ m * (((m + 1 : ℕ) : A) * (m.factorial : A)) := by
      rw [← mul_assoc, (Nat.cast_commute (m + 1) ((-1 : A) ^ m)).eq, mul_assoc]
    rw [e1, ← mul_assoc, e2]; push_cast; noncomm_ring

/-- the horizontal homotopies -/
theorem ad_id (hp : p.Prime) (hp3 : 3 ≤ p) (h0 : (p : A) = 0) {z t x : A} (h : t * z - z * t = x)
    (hx : ∀ b, x * b = b * x) :
    ∑ i ∈ Finset.range p, z ^ i * t ^ (p - 1) * z ^ (p - 1 - i) = - x ^ (p - 1) := by
  rw [ad_sum hp h0, ad_pow h hx]
  have := Fact.mk hp
  have h1 : (((p - 1).factorial : ℕ) : A) = -1 := by
    have := ZMod.wilsons_lemma p
    have h2 : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [this]; simp
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h2
    have h3 : (((p - 1).factorial + 1 : ℕ) : A) = 0 := by rw [hc, Nat.cast_mul, h0, zero_mul]
    push_cast at h3; exact eq_neg_of_add_eq_zero_left h3
  have h2 : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨c, hc⟩ := h; exact ⟨c, by omega⟩
  rw [h1, h2.neg_one_pow]; simp

theorem ad_split (hp : 1 ≤ p) (z T : A) :
    z * (∑ i ∈ Finset.range (p - 1), z ^ i * T * z ^ (p - 1 - 1 - i)) + T * z ^ (p - 1) =
      ∑ i ∈ Finset.range p, z ^ i * T * z ^ (p - 1 - i) ∧
    z ^ (p - 1) * T + (∑ i ∈ Finset.range (p - 1), z ^ i * T * z ^ (p - 1 - 1 - i)) * z =
      ∑ i ∈ Finset.range p, z ^ i * T * z ^ (p - 1 - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show m - (i + 1) = m - 1 - i by omega, pow_succ']; simp only [mul_assoc]
  · rw [Finset.sum_range_succ, Finset.sum_mul, add_comm]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show m - i = m - 1 - i + 1 by omega, pow_succ]; simp only [mul_assoc]

/-- signs -/
structure Sg (E O : A) : Prop where
  EE : E * E = E
  OO : O * O = O
  EO : E * O = 0
  OE : O * E = 0
  one : E + O = 1

theorem Sg.tot {E O d z w c : A} (S : Sg E O) (dd : d * d = 0) (Ed : E * d = d * O)
    (Od : O * d = d * E) (Ez : E * z = z * E) (Oz : O * z = z * O) (Ew : E * w = w * E)
    (Ow : O * w = w * O) (dz : d * z = z * d) (dw : d * w = w * d) (h1 : z * w = c)
    (h2 : w * z = c) : (d + (z * E - w * O)) * (d + (w * E - z * O)) = c := by
  have : (d + (z * E - w * O)) * (d + (w * E - z * O)) = d * d + (d * w) * E - (d * z) * O
      + z * (E * d) - w * (O * d) + z * (E * w) * E - z * (E * z) * O - w * (O * w) * E
      + w * (O * z) * O := by noncomm_ring
  rw [this, dd, Ed, Od, Ez, Oz, Ew, Ow, dz, dw]
  have : 0 + w * d * E - z * d * O + z * (d * O) - w * (d * E) + z * (w * E) * E - z * (z * E) * O
      - w * (w * O) * E + w * (z * O) * O = (z * w) * (E * E) + (w * z) * (O * O)
      - z * z * (E * O) - w * w * (O * E) := by noncomm_ring
  rw [this, S.EE, S.OO, S.EO, S.OE, h1, h2, mul_zero, mul_zero, sub_zero, sub_zero, ← mul_add,
    S.one, mul_one]

theorem Sg.hor {E O z w T u a : A} (S : Sg E O) (Ez : E * z = z * E) (Oz : O * z = z * O)
    (Ew : E * w = w * E) (Ow : O * w = w * O) (ET : E * T = T * E) (OT : O * T = T * O)
    (Eu : E * u = u * E) (Ou : O * u = u * O) (h1 : w * T + u * z = a) (h2 : z * u + T * w = a) :
    (w * E - z * O) * (T * E - u * O) + (u * E - T * O) * (z * E - w * O) = a := by
  have : (w * E - z * O) * (T * E - u * O) + (u * E - T * O) * (z * E - w * O) =
      w * (E * T) * E - w * (E * u) * O - z * (O * T) * E + z * (O * u) * O
      + u * (E * z) * E - u * (E * w) * O - T * (O * z) * E + T * (O * w) * O := by noncomm_ring
  rw [this, Ez, Oz, Ew, Ow, ET, OT, Eu, Ou]
  have : w * (T * E) * E - w * (u * E) * O - z * (T * O) * E + z * (u * O) * O
      + u * (z * E) * E - u * (w * E) * O - T * (z * O) * E + T * (w * O) * O =
      (w * T + u * z) * (E * E) + (z * u + T * w) * (O * O) - (w * u + u * w) * (E * O)
       - (z * T + T * z) * (O * E) := by noncomm_ring
  rw [this, S.EE, S.OO, S.EO, S.OE, h1, h2, mul_zero, mul_zero, sub_zero, sub_zero, ← mul_add,
    S.one, mul_one]

end Ad

section EvOd
variable (W : Type*) [CommRing W] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

/-- even part -/
def Ev (q : α → ℤ) : Matrix α α W := diagonal fun a => if Even (q a) then 1 else 0
/-- odd part -/
def Od (q : α → ℤ) : Matrix α α W := diagonal fun a => if Even (q a) then 0 else 1

theorem sg (q : α → ℤ) : Sg (Ev W q) (Od W q) := by
  constructor <;> simp only [Ev, Od, diagonal_mul_diagonal, diagonal_add, ← diagonal_one,
    ← diagonal_zero] <;> congr 1 <;> ext a <;> split_ifs <;> simp

variable {W}
theorem Deg.ev {q₁ : α → ℤ} {q₂ : β → ℤ} {e : ℤ} {M : Matrix α β W} (h : Deg q₁ q₂ e M) :
    (Even e → Ev W q₁ * M = M * Ev W q₂ ∧ Od W q₁ * M = M * Od W q₂) ∧
    (Odd e → Ev W q₁ * M = M * Od W q₂ ∧ Od W q₁ * M = M * Ev W q₂) := by
  refine ⟨fun he => ⟨?_, ?_⟩, fun he => ⟨?_, ?_⟩⟩ <;> ext a b <;>
    simp only [Ev, Od, diagonal_mul, mul_diagonal] <;> by_cases h0 : M a b = 0
  all_goals first
    | (simp [h0]; done)
    | (rw [h a b h0]; try rw [← Int.not_even_iff_odd] at he
       by_cases hb : Even (q₂ b) <;> simp [Int.even_add, he, hb])

end EvOd

section DD
variable {W : Type*} [CommRing W] {α : Type*} [Fintype α] [DecidableEq α] {q : α → ℤ}

/-- horizontal part from even to odd total degree -/
def dA (p : ℕ) (q : α → ℤ) (z : Matrix α α W) : Matrix α α W := z * Ev W q - z ^ (p - 1) * Od W q
/-- horizontal part from odd to even total degree -/
def dB (p : ℕ) (q : α → ℤ) (z : Matrix α α W) : Matrix α α W := z ^ (p - 1) * Ev W q - z * Od W q

variable {p : ℕ} {z d : Matrix α α W}

theorem deg_dA (hz : Deg q q 0 z) : Deg q q 0 (dA p q z) :=
  (hz.mul (Deg.diag _) (by simp)).sub ((hz.pow0 _).mul (Deg.diag _) (by simp))
theorem deg_dB (hz : Deg q q 0 z) : Deg q q 0 (dB p q z) :=
  ((hz.pow0 _).mul (Deg.diag _) (by simp)).sub (hz.mul (Deg.diag _) (by simp))

theorem dAB (hp : 1 ≤ p) (hz : Deg q q 0 z) (hd : Deg q q 1 d) (dd : d * d = 0) (dz : d * z = z * d)
    {w : W} (hw : z ^ p = w • 1) :
    (d + dA p q z) * (d + dB p q z) = w • 1 ∧ (d + dB p q z) * (d + dA p q z) = w • 1 := by
  obtain ⟨e1, e2⟩ := hz.ev.1 (by simp)
  obtain ⟨e3, e4⟩ := (hz.pow0 (p - 1)).ev.1 (by simp)
  obtain ⟨e5, e6⟩ := hd.ev.2 (by simp)
  have dw : d * z ^ (p - 1) = z ^ (p - 1) * d := (show Commute d z from dz).pow_right _
  have m1 : z * z ^ (p - 1) = w • 1 := by rw [← pow_succ', Nat.sub_add_cancel hp, hw]
  have m2 : z ^ (p - 1) * z = w • 1 := by rw [← pow_succ, Nat.sub_add_cancel hp, hw]
  exact ⟨(sg W q).tot dd e5 e6 e1 e2 e3 e4 dz dw m1 m2, (sg W q).tot dd e5 e6 e3 e4 e1 e2 dw dz m2 m1⟩

/-- total homotopy for a power of the variable -/
theorem dAB_tors (hp : p.Prime) (hp3 : 3 ≤ p) (h0 : (p : W) = 0) (hz : Deg q q 0 z)
    (hd : Deg q q 1 d) (dd : d * d = 0) (dz : d * z = z * d) (hw : z ^ p = 0)
    {t : Matrix α α W} (ht : Deg q q 0 t) {x : W} (hx : t * z - z * t = x • 1) :
    ∃ N : ℕ, ∃ s s' : Matrix α α W,
      (d + dB p q z) * s + s' * (d + dA p q z) = (x ^ N) • 1 ∧
      (d + dA p q z) * s' + s * (d + dB p q z) = (x ^ N) • 1 := by
  obtain ⟨M, hM⟩ := exists_bound q
  obtain ⟨hAB, hBA⟩ := dAB (p := p) (w := 0) hp.one_le hz hd dd dz (by simpa using hw)
  rw [zero_smul] at hAB hBA
  set T := t ^ (p - 1) with hT
  set u := ∑ i ∈ Finset.range (p - 1), z ^ i * T * z ^ (p - 1 - 1 - i) with hu
  have dT : Deg q q 0 T := ht.pow0 _
  have du : Deg q q 0 u := Deg.sum _ fun i _ =>
    ((hz.pow0 i).mul dT (add_zero 0)).mul (hz.pow0 _) (add_zero 0)
  obtain ⟨e1, e2⟩ := hz.ev.1 (by simp)
  obtain ⟨e3, e4⟩ := (hz.pow0 (p - 1)).ev.1 (by simp)
  obtain ⟨e5, e6⟩ := dT.ev.1 (by simp)
  obtain ⟨e7, e8⟩ := du.ev.1 (by simp)
  obtain ⟨s1, s2⟩ := ad_split hp.one_le z T
  have p0 : ((p : ℕ) : Matrix α α W) = 0 := by
    rw [← diagonal_natCast, h0]; simp
  rw [ad_id hp hp3 p0 hx (by intro b; simp)] at s1 s2
  set a : W := - x ^ (p - 1) with ha
  have ha' : -(x • (1 : Matrix α α W)) ^ (p - 1) = a • 1 := by
    rw [smul_pow, one_pow, ha, neg_smul]
  rw [ha'] at s1 s2
  have k1 := (sg W q).hor e1 e2 e3 e4 e5 e6 e7 e8 s2 s1
  have k2 := (sg W q).hor e3 e4 e1 e2 e7 e8 e5 e6 s1 s2
  have g1 : Deg q q 0 (T * Ev W q - u * Od W q) :=
    (dT.mul (Deg.diag _) (by simp)).sub (du.mul (Deg.diag _) (by simp))
  have g2 : Deg q q 0 (u * Ev W q - T * Od W q) :=
    (du.mul (Deg.diag _) (by simp)).sub (dT.mul (Deg.diag _) (by simp))
  obtain ⟨s, s', h1, h2⟩ := tot_tors (M := M) (a := a • (1 : Matrix α α W)) hAB hBA (by intro b; simp)
    (t := T * Ev W q - u * Od W q) (t' := u * Ev W q - T * Od W q)
    (ν := d * (T * Ev W q - u * Od W q) + (u * Ev W q - T * Od W q) * d)
    (ν' := d * (u * Ev W q - T * Od W q) + (T * Ev W q - u * Od W q) * d)
    (by rw [← k1]; simp only [dA, dB]; noncomm_ring)
    (by rw [← k2]; simp only [dA, dB]; noncomm_ring)
    (Deg.pow_eq_zero (Or.inl rfl) ((hd.mul g1 (by simp)).add (g2.mul hd (by simp))) hM)
    (Deg.pow_eq_zero (Or.inl rfl) ((hd.mul g2 (by simp)).add (g1.mul hd (by simp))) hM)
  have e : (a • (1 : Matrix α α W)) ^ M = (-1 : W) ^ M • (x ^ ((p - 1) * M)) • 1 := by
    rw [smul_pow, one_pow, ha, neg_pow, ← pow_mul, mul_smul]
  have sq : ((-1 : W) ^ M) * (-1) ^ M = 1 := by rw [← mul_pow]; simp
  refine ⟨(p - 1) * M, (-1 : W) ^ M • s, (-1 : W) ^ M • s', ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h1, e, smul_smul, sq, one_smul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h2, e, smul_smul, sq, one_smul]

end DD

end CarlssonFour.Per
