module

public import CarlssonFour.JordanAux

@[expose] public section

/-! The cokernel of a matrix over `R[Z]` and the homology at `Z = 0`. -/

open Matrix Polynomial

namespace CarlssonFour

universe u

variable {R : Type u} [CommRing R] {m : ℕ}

/-- constant vectors -/
noncomputable def cv : (Fin m → R) →ₗ[R] (Fin m → R[X]) where
  toFun x i := C (x i)
  map_add' x y := by ext1 i; simp
  map_smul' r x := by ext1 i; simp [smul_eq_C_mul]

/-- constant terms -/
noncomputable def lo : (Fin m → R[X]) →ₗ[R] (Fin m → R) where
  toFun w i := (w i).coeff 0
  map_add' x y := by ext1 i; simp
  map_smul' r x := by ext1 i; simp

/-- division by `Z`, dropping the constant term -/
noncomputable def dv : (Fin m → R[X]) →ₗ[R] (Fin m → R[X]) where
  toFun w i := divX (w i)
  map_add' x y := by ext1 i; simp [divX_add]
  map_smul' r x := by ext1 i; simp [smul_eq_C_mul, divX_C_mul]

theorem cv_add_dv (w : Fin m → R[X]) : cv (lo w) + (X : R[X]) • dv w = w := by
  ext1 i
  have := divX_mul_X_add (w i)
  simp only [cv, lo, dv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm X, add_comm]; exact this

theorem dv_X (w : Fin m → R[X]) : dv ((X : R[X]) • w) = w := by
  ext i n
  simp [dv, coeff_divX, coeff_X_mul]

theorem lo_X (w : Fin m → R[X]) : lo ((X : R[X]) • w) = 0 := by
  ext i; simp [lo]

theorem lo_cv (x : Fin m → R) : lo (cv x) = x := by
  ext i; simp [lo, cv]

theorem X_inj {u v : Fin m → R[X]} (h : (X : R[X]) • u = (X : R[X]) • v) : u = v := by
  rw [← dv_X u, h, dv_X]

/-- matrix of constant terms -/
noncomputable def c0 (A : Matrix (Fin m) (Fin m) R[X]) : Matrix (Fin m) (Fin m) R :=
  A.map fun f => f.coeff 0

theorem lo_mul (A : Matrix (Fin m) (Fin m) R[X]) (w : Fin m → R[X]) :
    lo (A *ᵥ w) = c0 A *ᵥ lo w := by
  ext i
  simp [lo, c0, mulVec, dotProduct, mul_coeff_zero]

theorem eq_X_dv {w : Fin m → R[X]} (h : lo w = 0) : (X : R[X]) • dv w = w := by
  have := cv_add_dv w
  rwa [h, map_zero, zero_add] at this

/-- cokernel -/
abbrev TT (A : Matrix (Fin m) (Fin m) R[X]) := (Fin m → R[X]) ⧸ LinearMap.range A.mulVecLin

/-- projection, linear over `R` -/
noncomputable def tk (A : Matrix (Fin m) (Fin m) R[X]) : (Fin m → R[X]) →ₗ[R] TT A :=
  (LinearMap.range A.mulVecLin).mkQ.restrictScalars R

/-- multiplication by `Z` -/
noncomputable def ze (A : Matrix (Fin m) (Fin m) R[X]) : Module.End R (TT A) where
  toFun t := (X : R[X]) • t
  map_add' := smul_add _
  map_smul' r t := smul_comm (X : R[X]) r t

theorem tk_surj (A : Matrix (Fin m) (Fin m) R[X]) : Function.Surjective (tk A) :=
  fun y => by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨w, rfl⟩

theorem tk_zero (A : Matrix (Fin m) (Fin m) R[X]) (w : Fin m → R[X]) :
    tk A w = 0 ↔ ∃ u, A *ᵥ u = w := by
  change (LinearMap.range A.mulVecLin).mkQ w = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

theorem ze_one (A : Matrix (Fin m) (Fin m) R[X]) (w : Fin m → R[X]) :
    ze A (tk A w) = tk A ((X : R[X]) • w) := rfl

theorem ze_pow (A : Matrix (Fin m) (Fin m) R[X]) (k : ℕ) (w : Fin m → R[X]) :
    (ze A ^ k) (tk A w) = tk A ((X ^ k : R[X]) • w) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, ze_one, smul_smul, ← pow_succ']

section
variable {A B : Matrix (Fin m) (Fin m) R[X]} {p : ℕ}

theorem mv (h : A * B = (X ^ p : R[X]) • 1) (w : Fin m → R[X]) :
    A *ᵥ (B *ᵥ w) = (X ^ p : R[X]) • w := by
  rw [mulVec_mulVec, h, smul_mulVec, one_mulVec]

theorem Xp_inj : ∀ (k : ℕ) {u v : Fin m → R[X]}, (X ^ k : R[X]) • u = (X ^ k : R[X]) • v → u = v
  | 0, u, v, h => by simpa using h
  | k + 1, u, v, h => by
    rw [pow_succ', mul_smul, mul_smul] at h
    exact Xp_inj k (X_inj h)

theorem mv_inj (h : B * A = (X ^ p : R[X]) • 1) {u v : Fin m → R[X]} (e : A *ᵥ u = A *ᵥ v) :
    u = v := by
  apply Xp_inj p
  rw [← mv h, ← mv h, e]

theorem ze_nilp (h : A * B = (X ^ p : R[X]) • 1) : ze A ^ p = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨w, rfl⟩ := tk_surj A y
  rw [ze_pow, LinearMap.zero_apply, tk_zero]
  exact ⟨_, mv h w⟩

/-- the first comparison map -/
noncomputable def g1 (A : Matrix (Fin m) (Fin m) R[X]) : (Fin m → R) →ₗ[R] TT A :=
  (tk A).comp (dv.comp ((A.mulVecLin.restrictScalars R).comp cv))

theorem g1_apply (x : Fin m → R) : g1 A x = tk A (dv (A *ᵥ cv x)) := rfl

theorem X_dv_cv {x : Fin m → R} (hx : c0 A *ᵥ x = 0) :
    (X : R[X]) • dv (A *ᵥ cv x) = A *ᵥ cv x := by
  apply eq_X_dv
  rw [lo_mul, lo_cv, hx]

theorem g1_mem {x : Fin m → R} (hx : c0 A *ᵥ x = 0) : ze A (g1 A x) = 0 := by
  rw [g1_apply, ze_one, X_dv_cv hx, tk_zero]
  exact ⟨_, rfl⟩

theorem g1_surj {y : TT A} (hy : ze A y = 0) : ∃ x, c0 A *ᵥ x = 0 ∧ g1 A x = y := by
  obtain ⟨w, rfl⟩ := tk_surj A y
  rw [ze_one, tk_zero] at hy
  obtain ⟨u, hu⟩ := hy
  refine ⟨lo u, by rw [← lo_mul, hu, lo_X], ?_⟩
  have e : A *ᵥ cv (lo u) = (X : R[X]) • (w - A *ᵥ dv u) := by
    have : cv (lo u) = u - (X : R[X]) • dv u := by
      rw [eq_sub_iff_add_eq, cv_add_dv]
    rw [this, mulVec_sub, hu, mulVec_smul, smul_sub]
  rw [g1_apply, e, dv_X, map_sub, sub_eq_self, tk_zero]
  exact ⟨_, rfl⟩

theorem qlen_one (hp : 1 ≤ p) (h : A * B = (X ^ p : R[X]) • 1) (h' : B * A = (X ^ p : R[X]) • 1) :
    qlen (LinearMap.range (c0 B).mulVecLin) (LinearMap.ker (c0 A).mulVecLin) =
      qlen (LinearMap.range (ze A ^ (p - 1))) (LinearMap.ker (ze A)) := by
  have hX : ∀ w : Fin m → R[X], (X : R[X]) • (X ^ (p - 1) : R[X]) • w = (X ^ p : R[X]) • w := by
    intro w
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hp]
  refine qlen_transport (g1 A) (fun x hx => g1_mem hx) ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := g1_surj hy
    exact ⟨x, hx, by simp⟩
  · intro x hx
    have hx' := X_dv_cv (A := A) hx
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := tk_surj A y
      rw [ze_pow, g1_apply, ← sub_eq_zero, ← map_sub, tk_zero] at hy
      obtain ⟨v, hv⟩ := hy
      have e : A *ᵥ cv x = A *ᵥ (B *ᵥ u - (X : R[X]) • v) := by
        rw [mulVec_sub, mv h, mulVec_smul, hv, smul_sub, hX, hx']; abel
      have e2 := congrArg lo (mv_inj h' e)
      rw [lo_cv, map_sub, lo_X, sub_zero, lo_mul] at e2
      exact ⟨lo u, e2.symm⟩
    · rintro ⟨u, hu⟩
      have hu : c0 B *ᵥ u = x := hu
      have e1 := cv_add_dv (B *ᵥ cv u)
      rw [lo_mul, lo_cv, hu] at e1
      have e2 : (X : R[X]) • dv (A *ᵥ cv x) =
          (X : R[X]) • ((X ^ (p - 1) : R[X]) • cv u - A *ᵥ dv (B *ᵥ cv u)) := by
        rw [hx', eq_sub_of_add_eq e1, mulVec_sub, mv h, mulVec_smul, smul_sub, hX]
      refine ⟨tk A (cv u), ?_⟩
      rw [ze_pow, g1_apply, X_inj e2, map_sub, eq_comm, sub_eq_self, tk_zero]
      exact ⟨_, rfl⟩

theorem qlen_two (hp : 1 ≤ p) (h : A * B = (X ^ p : R[X]) • 1) (h' : B * A = (X ^ p : R[X]) • 1) :
    qlen (LinearMap.range (c0 A).mulVecLin) (LinearMap.ker (c0 B).mulVecLin) =
      qlen (LinearMap.range (ze A)) (LinearMap.ker (ze A ^ (p - 1))) := by
  have hX : ∀ w : Fin m → R[X], (X : R[X]) • (X ^ (p - 1) : R[X]) • w = (X ^ p : R[X]) • w := by
    intro w
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hp]
  refine qlen_transport ((tk A).comp cv) ?_ ?_ ?_
  · intro x hx
    have hx' := X_dv_cv (A := B) hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ze_pow, tk_zero]
    refine ⟨dv (B *ᵥ cv x), X_inj ?_⟩
    rw [hX, ← mulVec_smul, hx', mv h]
  · intro y hy
    obtain ⟨w, rfl⟩ := tk_surj A y
    rw [LinearMap.mem_ker, ze_pow, tk_zero] at hy
    obtain ⟨u, hu⟩ := hy
    have e : A *ᵥ (B *ᵥ w) = A *ᵥ ((X : R[X]) • u) := by
      rw [mv h, mulVec_smul, hu, hX]
    refine ⟨lo w, ?_, tk A (dv w), ?_⟩
    · change c0 B *ᵥ lo w = 0
      rw [← lo_mul, mv_inj h' e, lo_X]
    · rw [ze_one, LinearMap.comp_apply, ← map_sub]
      congr 1
      rw [eq_sub_iff_add_eq, add_comm, cv_add_dv]
  · intro x hx
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := tk_surj A y
      rw [ze_one, LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, tk_zero] at hy
      obtain ⟨v, hv⟩ := hy
      have := congrArg lo hv
      rw [lo_mul, map_sub, lo_X, lo_cv, sub_zero] at this
      exact ⟨lo v, this⟩
    · rintro ⟨v, hv⟩
      have hv : c0 A *ᵥ v = x := hv
      have e1 := cv_add_dv (A *ᵥ cv v)
      rw [lo_mul, lo_cv, hv] at e1
      refine ⟨tk A (-dv (A *ᵥ cv v)), ?_⟩
      rw [ze_one, LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, tk_zero]
      exact ⟨cv v, by rw [smul_neg, sub_neg_eq_add, e1]⟩

/-- equality of the two homology lengths -/
theorem len_eq (hp : 1 ≤ p) (h : A * B = (X ^ p : R[X]) • 1) (h' : B * A = (X ^ p : R[X]) • 1) :
    Module.length R (Hgy (c0 A) (c0 B)) = Module.length R (Hgy (c0 B) (c0 A)) := by
  change qlen (LinearMap.range (c0 B).mulVecLin) (LinearMap.ker (c0 A).mulVecLin) =
    qlen (LinearMap.range (c0 A).mulVecLin) (LinearMap.ker (c0 B).mulVecLin)
  rw [qlen_one hp h h', qlen_two hp h h', qlen_nilp _ hp (ze_nilp h)]

/-- low degree vectors -/
noncomputable def lowv (k : Fin m → ℕ) : ((i : Fin m) → Fin (k i) → R) →ₗ[R] (Fin m → R[X]) where
  toFun x i := ((degreeLTEquiv R (k i)).symm (x i) : R[X])
  map_add' x y := by ext1 i; simp
  map_smul' r x := by ext1 i; simp

theorem lowv_deg (k : Fin m → ℕ) (x : (i : Fin m) → Fin (k i) → R) (i : Fin m) :
    (lowv k x i).degree < k i :=
  mem_degreeLT.1 ((degreeLTEquiv R (k i)).symm (x i)).2

theorem lowv_surj (k : Fin m → ℕ) (w : Fin m → R[X]) (hw : ∀ i, (w i).degree < k i) :
    ∃ x, lowv k x = w :=
  ⟨fun i => degreeLTEquiv R (k i) ⟨w i, mem_degreeLT.2 (hw i)⟩, by ext1 i; simp [lowv]⟩

theorem lowv_inj (k : Fin m → ℕ) : Function.Injective (lowv (R := R) k) := by
  intro x y h
  ext1 i
  exact (degreeLTEquiv R (k i)).symm.injective (Subtype.ext (congrFun h i))

theorem TT_finite [Nontrivial R] (h : A * B = (X ^ p : R[X]) • 1) : Module.Finite R (TT A) := by
  refine Module.Finite.of_surjective ((tk A).comp (lowv (fun _ => p))) ?_
  intro y
  obtain ⟨w, rfl⟩ := tk_surj A y
  obtain ⟨x, hx⟩ := lowv_surj (fun _ => p) (fun i => w i %ₘ (X ^ p : R[X])) (fun i => by
    simpa using degree_modByMonic_lt (w i) (monic_X_pow (R := R) p))
  refine ⟨x, ?_⟩
  rw [LinearMap.comp_apply, hx, eq_comm, ← sub_eq_zero, ← map_sub, tk_zero]
  refine ⟨B *ᵥ (fun i => w i /ₘ (X ^ p : R[X])), ?_⟩
  rw [mv h]
  ext1 i
  rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, eq_sub_iff_add_eq, add_comm, modByMonic_add_div]

theorem tri_inj {b : Fin m → ℕ} (hb : Function.Injective b) (ht : ∀ i j, b j < b i → A i j = 0)
    {k : Fin m → ℕ} (hd : ∀ i, ∃ e : ℤˣ, A i i = (e : ℤ) • X ^ k i) (w : Fin m → R[X])
    (hw : ∀ i, ((A *ᵥ w) i).degree < k i) : w = 0 := by
  classical
  by_contra hne
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => w i ≠ 0).exists_max_image b
    ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0⟩⟩
  have hi : w i ≠ 0 := (Finset.mem_filter.1 hi).2
  have e : (A *ᵥ w) i = A i i * w i := by
    refine Finset.sum_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)
    intro j _ hj
    rcases lt_or_gt_of_ne (fun h => hj (hb h) : b j ≠ b i) with h | h
    · exact (congrArg (· * w j) (ht i j h)).trans (zero_mul _)
    · have : w j = 0 := by
        by_contra h0
        exact absurd (hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)) (by omega)
      rw [this, mul_zero]
  obtain ⟨s, hs⟩ := hd i
  have hc : ∃ c, (w i).coeff c ≠ 0 := by
    by_contra h0; push Not at h0; exact hi (by ext n; simpa using h0 n)
  obtain ⟨c, hc⟩ := hc
  have h0 : ((A *ᵥ w) i).coeff (c + k i) = 0 :=
    coeff_eq_zero_of_degree_lt ((hw i).trans_le (by exact_mod_cast Nat.le_add_left _ _))
  rw [e, hs] at h0
  apply hc
  rcases Int.units_eq_one_or s with rfl | rfl <;> simpa [coeff_X_pow_mul] using h0

theorem finrank_TT [IsDomain R] (h : A * B = (X ^ p : R[X]) • 1)
    {b : Fin m → ℕ} (hb : Function.Injective b) (ht : ∀ i j, b j < b i → A i j = 0)
    {k : Fin m → ℕ} (hd : ∀ i, ∃ e : ℤˣ, A i i = (e : ℤ) • X ^ k i) :
    ∑ i, k i ≤ Module.finrank R (TT A) := by
  have := TT_finite h
  have hi : Function.Injective ((tk A).comp (lowv k)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [LinearMap.comp_apply, tk_zero] at hx
    obtain ⟨w, hw⟩ := hx
    have : w = 0 := tri_inj hb ht hd w (fun i => by rw [hw]; exact lowv_deg k x i)
    rw [this, mulVec_zero] at hw
    exact lowv_inj k (by rw [← hw, map_zero])
  have := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi_fintype] using this

theorem finrank_ker_ge [IsDomain R] (hp : 1 ≤ p) (h : A * B = (X ^ p : R[X]) • 1)
    {b : Fin m → ℕ} (hb : Function.Injective b) (ht : ∀ i j, b j < b i → A i j = 0)
    {k : Fin m → ℕ} (hd : ∀ i, ∃ e : ℤˣ, A i i = (e : ℤ) • X ^ k i) {n : ℕ}
    (hk : ∑ i, k i = p * n) :
    n ≤ Module.finrank R (LinearMap.ker (c0 A).mulVecLin) := by
  have := TT_finite h
  have h1 := (finrank_TT h hb ht hd).trans (finrank_le_nilp _ (ze_nilp h))
  rw [hk] at h1
  refine (Nat.le_of_mul_le_mul_left h1 hp).trans ?_
  let g : LinearMap.ker (c0 A).mulVecLin →ₗ[R] LinearMap.ker (ze A) :=
    ((g1 A).comp (Submodule.subtype _)).codRestrict _ (fun x => g1_mem x.2)
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, e⟩ := g1_surj hy
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact Cardinal.toNat_le_toNat (LinearMap.rank_le_of_surjective g hg)
    ((Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 R _))

end

theorem finrank_ker_le [IsDomain R] {A B G G' : Matrix (Fin m) (Fin m) R} {r : R} (hr : r ≠ 0)
    (h : A * G + G' * B = r • 1) :
    Module.finrank R (LinearMap.ker A.mulVecLin) + Module.finrank R (LinearMap.ker B.mulVecLin)
      ≤ m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  let g : LinearMap.ker B.mulVecLin →ₗ[R] LinearMap.range A.mulVecLin :=
    ((r • LinearMap.id).comp (Submodule.subtype _)).codRestrict _ (fun x => by
      refine ⟨G *ᵥ x, ?_⟩
      have hx : B *ᵥ (x : Fin m → R) = 0 := x.2
      have := congrArg (fun M => M *ᵥ (x : Fin m → R)) h
      simp only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, smul_mulVec,
        one_mulVec] at this
      exact this)
  have hg : Function.Injective g := by
    intro x y e
    have e' : r • (x : Fin m → R) = r • (y : Fin m → R) := congrArg Subtype.val e
    exact Subtype.ext (smul_right_injective _ hr e')
  have h2 : Module.finrank R (LinearMap.ker B.mulVecLin) ≤
      Module.finrank R (LinearMap.range A.mulVecLin) :=
    Cardinal.toNat_le_toNat (LinearMap.rank_le_of_injective g hg)
      ((Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 R _))
  omega

end CarlssonFour
