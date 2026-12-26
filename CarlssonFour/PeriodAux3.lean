module

public import CarlssonFour.PeriodAux2

@[expose] public section

/-! The adapted contraction onto homology. -/

open Matrix

set_option linter.unusedSectionVars false

namespace CarlssonFour.Per

universe u
variable {k : Type u} [Field k] {p : ℕ}

/-- contraction onto homology with adapted basis -/
structure Con (X : FinData k p) (m : ℕ) where
  H : Matrix X.ι X.ι k
  j : Matrix X.ι (Fin m) k
  r : Matrix (Fin m) X.ι k
  q' : Fin m → ℤ
  ctr : Ctr X.d H j r
  dH : Deg X.q X.q (-1) H
  dj : Deg X.q q' 0 j
  dr : Deg q' X.q 0 r
  mono : Monotone q'
  up : ∀ c a b, b ≤ a → (r * X.y c * j) a b = 0

section flag
variable {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℤ)

/-- vectors of degree `r` -/
def Cr (r : ℤ) : Submodule k (ι → k) where
  carrier := {v | ∀ a, v a ≠ 0 → q a = r}
  add_mem' := by
    intro v w hv hw a h
    by_contra h'
    exact h (by rw [Pi.add_apply, not_not.1 (mt (hv a) h'), not_not.1 (mt (hw a) h'), add_zero])
  zero_mem' := by intro a h; simp at h
  smul_mem' := by
    intro c v hv a h
    exact hv a (right_ne_zero_of_mul (by simpa using h))

variable {q}

theorem Cr.mulVec {M : Matrix ι ι k} (hM : Deg q q 0 M) {r : ℤ} {v : ι → k} (hv : v ∈ Cr (k := k) q r) :
    M *ᵥ v ∈ Cr (k := k) q r := by
  intro a h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM a b (left_ne_zero_of_mul hb)
  have h2 := hv b (right_ne_zero_of_mul hb)
  omega

variable (d : Matrix ι ι k) (y : Fin 4 → Matrix ι ι k)

theorem exists_deg (hd : Deg q q 1 d) {F : Submodule k (ι → k)}
    (hF : ¬ LinearMap.ker d.mulVecLin ≤ F) :
    ∃ r : ℤ, ¬ LinearMap.ker d.mulVecLin ⊓ Cr q r ≤ F := by
  by_contra h
  push Not at h
  apply hF
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  have h1 : v = ∑ r ∈ Finset.univ.image q, fun a => if q a = r then v a else 0 := by
    ext a
    rw [Finset.sum_apply, Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  rw [h1]
  refine Submodule.sum_mem _ fun r _ => h r ⟨?_, ?_⟩
  · show d *ᵥ _ = 0
    ext a
    by_cases ha : q a = r + 1
    · have := congrFun hv a
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : d a b = 0
      · simp [hb]
      · have := hd a b hb
        dsimp only
        rw [ite_eq_left (by omega)]
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : d a b = 0
      · simp [hb]
      · have := hd a b hb
        dsimp only
        rw [ite_eq_right (by omega), mul_zero]
  · intro a ha
    by_contra h2
    exact ha (ite_eq_right h2)

theorem exists_soc {n : ℕ} (hy : ∀ c c', y c * y c' = y c' * y c) (hn : ∀ c, y c ^ n = 0)
    {F Wd : Submodule k (ι → k)} (hF : ∀ c, ∀ v ∈ F, y c *ᵥ v ∈ F)
    (hW : ∀ c, ∀ v ∈ Wd, y c *ᵥ v ∈ Wd) (h : ¬ Wd ≤ F) (s : Finset (Fin 4)) :
    ∃ v ∈ Wd, v ∉ F ∧ ∀ c ∈ s, y c *ᵥ v ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, h1, h2⟩ := not_le_iff_exists_mem_notMem.1 h
    exact ⟨v, h1, h2, by simp⟩
  | insert c s _ ih =>
    obtain ⟨v, h1, h2, h3⟩ := ih
    have ex : ∃ e, (y c ^ e) *ᵥ v ∈ F := ⟨n, by rw [hn]; simp⟩
    have hs := Nat.find_spec ex
    have hmin := fun m => Nat.find_min ex (m := m)
    rcases he : Nat.find ex with _ | e
    · rw [he] at hs; exact absurd (by simpa using hs) h2
    · rw [he] at hs
      refine ⟨(y c ^ e) *ᵥ v, ?_, hmin e (by omega), ?_⟩
      · clear hs he hmin
        induction e with
        | zero => simpa using h1
        | succ e ih => rw [pow_succ', ← mulVec_mulVec]; exact hW c _ ih
      · intro c' hc'
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · rw [mulVec_mulVec, ← pow_succ']; exact hs
        · have : y c' * y c ^ e = y c ^ e * y c' := (show Commute (y c') (y c) from hy _ _).pow_right _
          rw [mulVec_mulVec, this, ← mulVec_mulVec]
          have h4 := h3 c' hc'
          clear hs he hmin this
          induction e with
          | zero => simpa using h4
          | succ e ih => rw [pow_succ', ← mulVec_mulVec]; exact hF c _ ih

theorem flag {n : ℕ} (hd : Deg q q 1 d) (hy : ∀ c c', y c * y c' = y c' * y c)
    (hyd : ∀ c, y c * d = d * y c) (hn : ∀ c, y c ^ n = 0) (hyq : ∀ c, Deg q q 0 (y c)) (m : ℕ) :
    ∀ F : Submodule k (ι → k), F ≤ LinearMap.ker d.mulVecLin → (∀ c, ∀ v ∈ F, y c *ᵥ v ∈ F) →
      Module.finrank k (LinearMap.ker d.mulVecLin) = Module.finrank k F + m →
      ∃ (v : Fin m → ι → k) (q' : Fin m → ℤ), Monotone q' ∧
        (∀ i, v i ∈ LinearMap.ker d.mulVecLin) ∧ (∀ i, v i ∈ Cr (k := k) q (q' i)) ∧
        (∀ c i, y c *ᵥ v i ∈ F ⊔ Submodule.span k (v '' {l | l < i})) ∧
        F ⊔ Submodule.span k (Set.range v) = LinearMap.ker d.mulVecLin ∧
        ∀ a : Fin m → k, ∑ i, a i • v i ∈ F → a = 0 := by
  classical
  induction m with
  | zero =>
    intro F hF _ hr
    refine ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun _ a => a.elim0, ?_, fun a _ => Subsingleton.elim _ _⟩
    rw [Set.range_eq_empty, Submodule.span_empty, sup_bot_eq]
    exact Submodule.eq_of_le_of_finrank_eq hF (by omega)
  | succ m ih =>
    intro F hF hFy hr
    set K := LinearMap.ker d.mulVecLin with hK
    have hne : ¬ K ≤ F := by
      intro h; have := le_antisymm h hF; rw [this] at hr; omega
    have hnz : ∀ r, ¬ K ⊓ Cr q r ≤ F → r ∈ Finset.univ.image q := by
      intro r hr
      by_contra h
      apply hr
      intro v hv
      have : v = 0 := by
        ext a; by_contra ha
        exact h (Finset.mem_image.2 ⟨a, Finset.mem_univ _, hv.2 a ha⟩)
      rw [this]; exact F.zero_mem
    obtain ⟨r1, hr1⟩ := exists_deg d hd hne
    obtain ⟨r, hr0, hmin⟩ := Finset.exists_min_image
      ((Finset.univ.image q).filter fun r => ¬ K ⊓ Cr q r ≤ F) id
      ⟨r1, Finset.mem_filter.2 ⟨hnz _ hr1, hr1⟩⟩
    have hr0 := (Finset.mem_filter.1 hr0).2
    have hKy : ∀ c, ∀ v ∈ K, y c *ᵥ v ∈ K := by
      intro c v hv
      rw [hK, LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      rw [mulVec_mulVec, ← hyd, ← mulVec_mulVec, hv, mulVec_zero]
    obtain ⟨v0, hv0, hv0F, hv0y⟩ := exists_soc (Wd := K ⊓ Cr q r) y hy hn hFy
      (fun c v hv => ⟨hKy c v hv.1, Cr.mulVec (hyq c) hv.2⟩) hr0 Finset.univ
    set F' := F ⊔ Submodule.span k {v0} with hF'
    have hF'K : F' ≤ K := sup_le hF (by rw [Submodule.span_singleton_le_iff_mem]; exact hv0.1)
    have hrk : Module.finrank k F' = Module.finrank k F + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq F (Submodule.span k {v0})
      have h2 : F ⊓ Submodule.span k {v0} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hx1, hx2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((F.smul_mem_iff hc).1 hx1) hv0F
      rw [h2, finrank_bot, finrank_span_singleton (by rintro rfl; exact hv0F F.zero_mem)] at h1
      omega
    obtain ⟨v, q', g1, g2, g3, g4, g5, g6⟩ := ih F' hF'K (by
      intro c x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [mulVec_add, mulVec_smul]
      exact Submodule.mem_sup_left (F.add_mem (hFy c a ha)
        (F.smul_mem _ (hv0y c (Finset.mem_univ _))))) (by omega)
    have hlow : ∀ i, r ≤ q' i := by
      intro i
      have hi : ¬ K ⊓ Cr q (q' i) ≤ F := by
        intro h
        have h1 : v i ∈ F' := Submodule.mem_sup_left (h ⟨g2 i, g3 i⟩)
        have h2 := g6 (Pi.single i 1) (by
          simpa [Pi.single_apply, ite_smul] using h1)
        have := congrFun h2 i
        simp at this
      exact hmin _ (Finset.mem_filter.2 ⟨hnz _ hi, hi⟩)
    refine ⟨Fin.cons v0 v, Fin.cons r q', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact le_rfl
        | succ b => simpa using hlow b
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp)
        | succ b => simpa using g1 (by simpa using hab)
    · intro i
      induction i using Fin.cases with
      | zero => exact hv0.1
      | succ i => exact g2 i
    · intro i
      induction i using Fin.cases with
      | zero => exact hv0.2
      | succ i => exact g3 i
    · intro c i
      induction i using Fin.cases with
      | zero => exact Submodule.mem_sup_left (hv0y c (Finset.mem_univ _))
      | succ i =>
        refine (?_ : F' ⊔ _ ≤ _) (g4 c i)
        refine sup_le (sup_le le_sup_left ?_) ?_
        · refine le_sup_of_le_right (Submodule.span_mono ?_)
          rintro _ rfl
          exact ⟨0, by simp, by simp⟩
        · refine le_sup_of_le_right (Submodule.span_mono ?_)
          rintro _ ⟨l, hl, rfl⟩
          exact ⟨l.succ, by simpa using hl, by simp⟩
    · rw [← g5, hF', sup_assoc, ← Submodule.span_union, Fin.range_cons, Set.insert_eq]
    · intro a ha
      rw [Fin.sum_univ_succ] at ha
      simp only [Fin.cons_zero, Fin.cons_succ] at ha
      have h1 : (fun i : Fin m => a i.succ) = 0 := by
        apply g6
        have : ∑ i : Fin m, a i.succ • v i = (a 0 • v0 + ∑ i : Fin m, a i.succ • v i) - a 0 • v0 := by
          abel
        rw [this]
        exact F'.sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      have h2 : ∀ i : Fin m, a i.succ = 0 := fun i => congrFun h1 i
      simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at ha
      ext i
      induction i using Fin.cases with
      | zero =>
        by_contra h0
        exact hv0F ((F.smul_mem_iff h0).1 ha)
      | succ i => exact h2 i

end flag

/-- a homogeneous special contraction of `d` -/
theorem exists_H {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℤ} {d : Matrix ι ι k}
    (hd : Deg q q 1 d) (dd : d * d = 0) :
    ∃ H : Matrix ι ι k, Deg q q (-1) H ∧ H * H = 0 ∧ H * d * H = H ∧ d * H * d = d := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix ι ι k, d * G * d = d := by
    let f := d.mulVecLin
    obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
    obtain ⟨g, hg⟩ := LinearMap.exists_extend s
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    apply Matrix.toLin'.injective
    show (d * LinearMap.toMatrix' g * d).mulVecLin = d.mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
    ext1 x
    ext1
    have h1 : g (f (Pi.single x 1)) = s (f.rangeRestrict (Pi.single x 1)) := by
      rw [← hg]; rfl
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict (Pi.single x 1)))
    change f (g (f (Pi.single x 1))) = f (Pi.single x 1)
    rw [h1]; exact h2
  let G' : Matrix ι ι k := fun a b => if q a = q b + -1 then G a b else 0
  have dG' : Deg q q (-1) G' := by
    intro a b h; by_contra h'; exact h (ite_eq_right h')
  have hG' : d * G' * d = d := by
    ext a b
    by_cases h : q a = q b + 1
    · conv_rhs => rw [← hG]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : d c b = 0
      · simp [hc]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : d a e = 0
      · simp [he]
      have h1 := hd _ _ hc
      have h2 := hd _ _ he
      congr 1
      exact ite_eq_left (by omega)
    · rw [not_not.1 (mt (hd a b) h)]
      by_contra h'
      exact h (by simpa using ((hd.mul dG' (add_neg_cancel 1)).mul hd (zero_add 1)) a b h')
  set H0 := G' * d * G' with hH0
  have dH0 : Deg q q (-1) H0 := (dG'.mul hd (neg_add_cancel 1)).mul dG' (zero_add (-1))
  have a1 : d * H0 * d = d := by
    calc d * H0 * d = (d * G' * d) * G' * d := by rw [hH0]; simp only [mul_assoc]
      _ = d := by rw [hG', hG']
  have a2 : H0 * d * H0 = H0 := by
    calc H0 * d * H0 = G' * (d * H0 * d) * G' := by rw [hH0]; simp only [mul_assoc]
      _ = H0 := by rw [a1]
  refine ⟨H0 * (1 - H0 * d), dH0.mul (Deg.one.sub (dH0.mul hd (neg_add_cancel 1))) (add_zero (-1)),
    ?_, ?_, ?_⟩
  · calc H0 * (1 - H0 * d) * (H0 * (1 - H0 * d)) = H0 * (H0 - H0 * d * H0) * (1 - H0 * d) := by
          noncomm_ring
      _ = 0 := by rw [a2]; simp
  · calc H0 * (1 - H0 * d) * d * (H0 * (1 - H0 * d))
        = (H0 * d * H0 - H0 * H0 * (d * d) * H0) * (1 - H0 * d) := by noncomm_ring
      _ = _ := by rw [a2, dd]; simp
  · calc d * (H0 * (1 - H0 * d)) * d = d * H0 * d - d * H0 * H0 * (d * d) := by noncomm_ring
      _ = d := by rw [a1, dd]; simp

theorem exists_con (X : FinData k p) : Nonempty (Con X X.h) := by
  classical
  have hd : Deg X.q X.q 1 X.d := X.d_deg
  have hy : ∀ c, Deg X.q X.q 0 (X.y c) := fun c a b h => by simpa using X.y_deg c a b h
  obtain ⟨H, dH, HH, HdH, dHd⟩ := exists_H hd X.d_sq
  set d := X.d with hdd
  have dd : d * d = 0 := X.d_sq
  set I := LinearMap.range d.mulVecLin with hI
  set K := LinearMap.ker d.mulVecLin with hK
  have hIK : I ≤ K := by
    rintro _ ⟨x, rfl⟩
    rw [hK, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, dd, zero_mulVec]
  have hrk : Module.finrank k K = Module.finrank k I + X.h := by
    have h1 := Submodule.finrank_quotient_add_finrank (I.comap K.subtype)
    rw [(Submodule.comapSubtypeEquivOfLe hIK).finrank_eq] at h1
    rw [← h1, add_comm]; rfl
  obtain ⟨v, q', g1, g2, g3, g4, g5, g6⟩ := flag d X.y hd X.y_comm X.y_d X.y_pow hy X.h I hIK (by
    rintro c _ ⟨x, rfl⟩
    refine ⟨X.y c *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, X.y_d]) hrk
  set P := 1 - d * H - H * d with hP
  have dP : d * P = 0 := by
    have : d * P = d - d * d * H - d * H * d := by rw [hP]; noncomm_ring
    rw [this, dd, dHd]; simp
  have Pd : P * d = 0 := by
    have : P * d = d - d * H * d - H * (d * d) := by rw [hP]; noncomm_ring
    rw [this, dd, dHd]; simp
  have HP : H * P = 0 := by
    have : H * P = H - H * d * H - H * H * d := by rw [hP]; noncomm_ring
    rw [this, HH, HdH]; simp
  have PH : P * H = 0 := by
    have : P * H = H - d * (H * H) - H * d * H := by rw [hP]; noncomm_ring
    rw [this, HH, HdH]; simp
  have PP : P * P = P := by
    have : P * P = P - P * d * H - P * H * d := by
      conv_lhs => rw [hP, mul_sub, mul_sub, ← hP, mul_one, ← mul_assoc, ← mul_assoc]
    rw [this, Pd, PH]; simp
  have dgP : Deg X.q X.q 0 P :=
    (Deg.one.sub (hd.mul dH (add_neg_cancel 1))).sub (dH.mul hd (neg_add_cancel 1))
  let J0 : Matrix X.ι (Fin X.h) k := fun a i => v i a
  have hJ0 : ∀ a, J0 *ᵥ a = ∑ i, a i • v i := by
    intro a; ext b
    simp [J0, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have dgJ0 : Deg X.q q' 0 J0 := fun a i h => by simpa using g3 i a h
  have dJ0 : d * J0 = 0 := by
    ext a i; exact congrFun (g2 i) a
  set j := P * J0 with hj
  have dgj : Deg X.q q' 0 j := dgP.mul dgJ0 (add_zero 0)
  have jinj : ∀ a, j *ᵥ a = 0 → a = 0 := by
    intro a ha
    apply g6
    rw [← hJ0]
    refine ⟨H *ᵥ (J0 *ᵥ a), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
    have : P * J0 = J0 - d * H * J0 := by
      rw [hP, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc H, dJ0,
        Matrix.mul_zero, sub_zero]
    rw [hj, this, sub_mulVec, sub_eq_zero] at ha
    exact ha.symm
  have jinj' : ∀ {l : Type} (M N : Matrix (Fin X.h) l k), j * M = j * N → M = N := by
    intro l M N h
    ext a b
    have : j *ᵥ ((fun a => M a b) - (fun a => N a b)) = 0 := by
      rw [mulVec_sub, sub_eq_zero]
      ext c; exact congrFun (congrFun h c) b
    exact congrFun (sub_eq_zero.1 (jinj _ this)) a
  have ex : ∀ u, ∃ a, j *ᵥ a = P *ᵥ u := by
    intro u
    have h1 : P *ᵥ u ∈ K := by
      rw [hK, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, dP, zero_mulVec]
    rw [hK, ← g5] at h1
    obtain ⟨_, ⟨x, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hw
    refine ⟨a, ?_⟩
    have := congrArg (fun x => P *ᵥ x) e
    rw [mulVec_add, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, Pd, zero_mulVec, zero_add, PP,
      ← hJ0, mulVec_mulVec] at this
    exact this
  choose φ hφ using ex
  let r0 : Matrix (Fin X.h) X.ι k := fun i b => φ (Pi.single b 1) i
  have hr0 : j * r0 = P := by
    ext a b
    have := congrFun (hφ (Pi.single b 1)) a
    rw [mulVec_single_one] at this
    exact this
  let r : Matrix (Fin X.h) X.ι k := fun i b => if q' i = X.q b then r0 i b else 0
  have dgr : Deg q' X.q 0 r := by
    intro a b h; by_contra h'; exact h (ite_eq_right (by simpa using h'))
  have hr : j * r = P := by
    ext a b
    by_cases h : X.q a = X.q b
    · rw [← hr0, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : j a i = 0
      · simp [hc]
      have := dgj a i hc
      congr 1
      exact ite_eq_left (by omega)
    · rw [not_not.1 (mt (dgP a b) (by simpa using h))]
      by_contra h'
      exact h (by simpa using (dgj.mul dgr (add_zero 0)) a b h')
  refine ⟨⟨H, j, r, q', ⟨?_, hr, HH, ?_, ?_, ?_, ?_⟩, dH, dgj, dgr, g1, ?_⟩⟩
  · apply jinj'
    rw [← Matrix.mul_assoc, hr, hj, ← Matrix.mul_assoc, PP, Matrix.mul_one]
  · rw [hj, ← Matrix.mul_assoc, HP, Matrix.zero_mul]
  · apply jinj'
    rw [← Matrix.mul_assoc, hr, PH, Matrix.mul_zero]
  · rw [hj, ← Matrix.mul_assoc, dP, Matrix.zero_mul]
  · apply jinj'
    rw [← Matrix.mul_assoc, hr, Pd, Matrix.mul_zero]
  · intro c a b hab
    have h1 : j * (r * X.y c * j) = P * (X.y c * J0) := by
      have e0 : P * (X.y c * (d * (H * J0))) = 0 := by
        rw [← Matrix.mul_assoc (X.y c), X.y_d, Matrix.mul_assoc d, ← Matrix.mul_assoc P, Pd,
          Matrix.zero_mul]
      have e1 : j = J0 - d * (H * J0) := by
        rw [hj, hP, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc H, dJ0,
          Matrix.mul_zero, sub_zero, Matrix.mul_assoc]
      have e2 : j * (r * X.y c * j) = P * (X.y c * j) := by
        rw [← hr]; simp only [Matrix.mul_assoc]
      rw [e2, e1, Matrix.mul_sub, Matrix.mul_sub, e0, sub_zero]
    obtain ⟨_, ⟨x, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (g4 c b)
    have h2 : ∃ a : Fin X.h → k, (∀ i, b ≤ i → a i = 0) ∧ J0 *ᵥ a = w := by
      clear e
      induction hw using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨l, hl, rfl⟩ := hu
        refine ⟨Pi.single l 1, fun i hi => Pi.single_eq_of_ne ?_ _, ?_⟩
        · rintro rfl; exact absurd hl (not_lt.2 hi)
        · rw [mulVec_single_one]; rfl
      | zero => exact ⟨0, fun _ _ => rfl, mulVec_zero _⟩
      | add u u' _ _ h h' =>
        obtain ⟨a, ha, rfl⟩ := h
        obtain ⟨a', ha', rfl⟩ := h'
        exact ⟨a + a', fun i hi => by simp [ha i hi, ha' i hi], mulVec_add _ _ _⟩
      | smul e u _ h =>
        obtain ⟨a, ha, rfl⟩ := h
        exact ⟨e • a, fun i hi => by simp [ha i hi], mulVec_smul _ _ _⟩
    obtain ⟨a', ha', e'⟩ := h2
    have h3 : j *ᵥ ((fun i => (r * X.y c * j) i b) - a') = 0 := by
      have t1 : j *ᵥ (fun i => (r * X.y c * j) i b) = P *ᵥ (X.y c *ᵥ v b) := by
        ext i
        have := congrFun (congrFun h1 i) b
        exact this
      rw [mulVec_sub, t1, ← e, mulVec_add, mulVecLin_apply, mulVec_mulVec, Pd, zero_mulVec,
        zero_add, ← e', mulVec_mulVec, ← hj, sub_self]
    have h4 := congrFun (jinj _ h3) a
    simp only [Pi.sub_apply, ha' a hab, sub_zero] at h4
    exact h4

end CarlssonFour.Per
