module

public import CarlssonFour.Assemble

@[expose] public section

/-! From bounded complexes of free modules over the group algebra to matrix data. -/

open Matrix Module

namespace CarlssonFour

universe u v

section bridge
variable {k : Type u} [Field k] {p : ℕ}

/-- Matrix data from linear maps in a homogeneous basis. -/
noncomputable def FinData.ofLinear {ι : Type} [Fintype ι] [DecidableEq ι] {M : Type v}
    [AddCommGroup M] [Module k M] (b : Basis ι k M) (q : ι → ℤ) (D : M →ₗ[k] M)
    (Y T : Fin 4 → M →ₗ[k] M)
    (D_sq : D * D = 0)
    (D_deg : ∀ a c, b.repr (D (b c)) a ≠ 0 → q a = q c + 1)
    (Y_deg : ∀ i a c, b.repr (Y i (b c)) a ≠ 0 → q a = q c)
    (T_deg : ∀ i a c, b.repr (T i (b c)) a ≠ 0 → q a = q c)
    (Y_comm : ∀ c c', Y c * Y c' = Y c' * Y c) (Y_D : ∀ c, Y c * D = D * Y c)
    (Y_pow : ∀ c, Y c ^ p = 0) (T_Y : ∀ c, T c * Y c - Y c * T c = 1)
    (T_Y_ne : ∀ c c', c ≠ c' → T c * Y c' = Y c' * T c)
    (card_dvd : ∀ r : ℤ, p ^ 4 ∣ (Finset.univ.filter fun a => q a = r).card) : FinData k p :=
  let φ := LinearMap.toMatrixAlgEquiv b
  { ι := ι
    q := q
    d := φ D
    y := fun c => φ (Y c)
    t := fun c => φ (T c)
    d_sq := by rw [← map_mul, D_sq, map_zero]
    d_deg := fun a c h => D_deg a c (by simpa [φ, LinearMap.toMatrixAlgEquiv_apply] using h)
    y_deg := fun i a c h => Y_deg i a c (by simpa [φ, LinearMap.toMatrixAlgEquiv_apply] using h)
    t_deg := fun i a c h => T_deg i a c (by simpa [φ, LinearMap.toMatrixAlgEquiv_apply] using h)
    y_comm := fun c c' => by rw [← map_mul, Y_comm, map_mul]
    y_d := fun c => by rw [← map_mul, Y_D, map_mul]
    y_pow := fun c => by rw [← map_pow, Y_pow, map_zero]
    t_y := fun c => by rw [← map_mul, ← map_mul, ← map_sub, T_Y, map_one]
    t_y_ne := fun c c' h => by rw [← map_mul, T_Y_ne c c' h, map_mul]
    card_dvd := card_dvd }

theorem finrank_hgy {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (D : V →ₗ[k] V) (h : D * D = 0) :
    finrank k (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype)
      + finrank k (LinearMap.range D) = finrank k (LinearMap.ker D) := by
  have hle : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun h x
  rw [← Submodule.finrank_quotient_add_finrank ((LinearMap.range D).comap (LinearMap.ker D).subtype)]
  congr 1
  exact ((Submodule.comapSubtypeEquivOfLe hle).finrank_eq).symm

theorem FinData.ofLinear_h {ι : Type} [Fintype ι] [DecidableEq ι] {M : Type v}
    [AddCommGroup M] [Module k M] (b : Basis ι k M) (q : ι → ℤ) (D : M →ₗ[k] M)
    (Y T : Fin 4 → M →ₗ[k] M) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) :
    (FinData.ofLinear (p := p) b q D Y T h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).h
      + finrank k (LinearMap.range D) = finrank k (LinearMap.ker D) := by
  haveI : FiniteDimensional k M := Module.Finite.of_basis b
  set d : (ι → k) →ₗ[k] (ι → k) := (LinearMap.toMatrixAlgEquiv b D).mulVecLin with hd
  have hconj : d = b.equivFun.toLinearMap ∘ₗ D ∘ₗ b.equivFun.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨m, rfl⟩ := b.equivFun.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact LinearMap.toMatrix_mulVec_repr b b D m
  have hsq : d * d = 0 := by
    rw [hd]
    have : LinearMap.toMatrixAlgEquiv b D * LinearMap.toMatrixAlgEquiv b D = 0 := by
      rw [← map_mul, h1, map_zero]
    refine LinearMap.ext fun x => ?_
    simp [Matrix.mulVec_mulVec, this]
  have hr : finrank k (LinearMap.range d) = finrank k (LinearMap.range D) := by
    rw [hconj, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact LinearEquiv.finrank_map_eq b.equivFun _
  have hk : finrank k (LinearMap.ker d) = finrank k (LinearMap.ker D) := by
    have e1 := LinearMap.finrank_range_add_finrank_ker d
    have e2 := LinearMap.finrank_range_add_finrank_ker D
    have e3 := b.equivFun.finrank_eq
    omega
  have := finrank_hgy d hsq
  rw [hr, hk] at this
  exact this

end bridge

section group
variable (k : Type u) [Field k] (p : ℕ)

/-- the elementary abelian group of rank four, written multiplicatively -/
abbrev Ea (p : ℕ) := Multiplicative (Fin 4 → ZMod p)

/-- the `c`-th generator -/
def gen (c : Fin 4) : Ea p := Multiplicative.ofAdd (Pi.single c 1)

/-- `g_c - 1` in the group algebra -/
noncomputable def yy (c : Fin 4) : MonoidAlgebra k (Ea p) := MonoidAlgebra.single (gen p c) 1 - 1

variable [Fact p.Prime] [CharP k p]

theorem yy_pow (c : Fin 4) : yy k p c ^ p = 0 := by
  haveI : CharP (MonoidAlgebra k (Ea p)) p := charP_of_injective_algebraMap
    (algebraMap k (MonoidAlgebra k (Ea p))).injective p
  haveI : ExpChar (MonoidAlgebra k (Ea p)) p := ExpChar.prime Fact.out
  rw [yy, sub_pow_char, MonoidAlgebra.single_pow, one_pow, one_pow]
  have : gen p c ^ p = 1 := by
    rw [gen, ← ofAdd_nsmul, ← ofAdd_zero]
    congr 1
    funext i
    simp
  rw [this, ← MonoidAlgebra.one_def, sub_self]

/-- the twisted derivation on the group algebra -/
noncomputable def der (c : Fin 4) : MonoidAlgebra k (Ea p) →ₗ[k] MonoidAlgebra k (Ea p) :=
  (MonoidAlgebra.basis (Ea p) k).constr k fun g =>
    MonoidAlgebra.single (g * (gen p c)⁻¹) (ZMod.castHom (dvd_refl p) k (g.toAdd c))

theorem der_single (c : Fin 4) (g : Ea p) :
    der k p c (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single (g * (gen p c)⁻¹) (ZMod.castHom (dvd_refl p) k (g.toAdd c)) := by
  rw [← MonoidAlgebra.basis_apply]
  exact Basis.constr_basis _ _ _ _

theorem der_yy (c c' : Fin 4) (x : MonoidAlgebra k (Ea p)) :
    der k p c (yy k p c' * x) - yy k p c' * der k p c x = if c = c' then x else 0 := by
  suffices h : (der k p c ∘ₗ LinearMap.mulLeft k (yy k p c')
      - LinearMap.mulLeft k (yy k p c') ∘ₗ der k p c)
      = if c = c' then LinearMap.id else 0 by
    have := LinearMap.congr_fun h x
    split_ifs at this ⊢ <;> simpa using this
  refine (MonoidAlgebra.basis (Ea p) k).ext fun g => ?_
  rw [MonoidAlgebra.basis_apply]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, der_single, yy,
    sub_mul, one_mul, map_sub, MonoidAlgebra.single_mul_single]
  have e : gen p c' * g * (gen p c)⁻¹ = gen p c' * (g * (gen p c)⁻¹) := mul_assoc _ _ _
  by_cases h : c = c'
  · subst h
    have e2 : gen p c * (g * (gen p c)⁻¹) = g := by rw [mul_comm g, mul_inv_cancel_left]
    rw [e, e2]
    have e3 : (Multiplicative.toAdd (gen p c * g)) c = 1 + g.toAdd c := by simp [gen]
    rw [e3, map_add, map_one, MonoidAlgebra.single_add]
    simp
  · have e3 : (Multiplicative.toAdd (gen p c' * g)) c = g.toAdd c := by simp [gen, h]
    rw [e, e3]
    simp [h]

end group

section family
variable {k : Type u} [Field k] {p : ℕ} (I : Finset ℤ) (V : ℤ → Type v)
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (d : ∀ i j, V i →ₗ[k] V j)

/-- the total differential -/
noncomputable def totD : (∀ i : I, V i) →ₗ[k] (∀ i : I, V i) :=
  LinearMap.pi fun j => ∑ i : I, d i j ∘ₗ LinearMap.proj i

variable (d_ne : ∀ i j, i + 1 ≠ j → d i j = 0) (d_sq : ∀ i j l, d j l ∘ₗ d i j = 0)

theorem totD_apply (f : ∀ i : I, V i) (j : I) : totD I V d f j = ∑ i : I, d i j (f i) := by
  simp [totD, LinearMap.sum_apply]

include d_sq in
theorem totD_sq : totD I V d * totD I V d = 0 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  rw [Module.End.mul_apply, totD_apply]
  simp only [totD_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  exact LinearMap.congr_fun (d_sq l i j) (f l)

variable [∀ i, FiniteDimensional k (V i)] (hI : ∀ i, i ∉ I → Subsingleton (V i))

include d_ne hI in
theorem totD_ker : LinearMap.ker (totD I V d) =
    Submodule.pi Set.univ fun i : I => LinearMap.ker (d i (i + 1)) := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_pi]
  constructor
  · intro h i _
    rw [LinearMap.mem_ker]
    by_cases hi : (i : ℤ) + 1 ∈ I
    · have := congrFun h ⟨_, hi⟩
      rw [totD_apply, Finset.sum_eq_single i] at this
      · exact this
      · intro j _ hj
        rw [d_ne _ _ (fun h => hj (Subtype.ext (by simpa using h)))]; rfl
      · simp
    · haveI := hI _ hi
      exact Subsingleton.elim _ _
  · intro h
    funext j
    rw [totD_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hij : (i : ℤ) + 1 = j
    · have := h i trivial
      rw [LinearMap.mem_ker] at this
      have key : ∀ l, (i : ℤ) + 1 = l → d i l (f i) = 0 := by rintro _ rfl; exact this
      exact key _ hij
    · rw [d_ne _ _ hij]; rfl

theorem finrank_pi_sub {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)] (K : ∀ i, Submodule k (W i)) :
    finrank k (Submodule.pi Set.univ K) = ∑ i, finrank k (K i) := by
  rw [← Module.finrank_pi_fintype k]
  refine LinearEquiv.finrank_eq
    { toFun := fun f i => ⟨f.1 i, f.2 i trivial⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i _ => (f i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include d_ne hI in
theorem totD_finrank_ker : finrank k (LinearMap.ker (totD I V d)) =
    ∑ i ∈ I, finrank k (LinearMap.ker (d i (i + 1))) := by
  rw [totD_ker I V d d_ne hI, finrank_pi_sub]
  exact Finset.sum_coe_sort I fun i => finrank k (LinearMap.ker (d i (i + 1)))

include d_ne hI in
theorem totD_finrank_range : finrank k (LinearMap.range (totD I V d)) =
    ∑ i ∈ I, finrank k (LinearMap.range (d i (i + 1))) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (totD I V d)
  rw [totD_finrank_ker I V d d_ne hI, Module.finrank_pi_fintype,
    Finset.sum_coe_sort I fun i => finrank k (V i)] at h1
  have h2 : ∑ i ∈ I, finrank k (V i) = ∑ i ∈ I, finrank k (LinearMap.range (d i (i + 1)))
      + ∑ i ∈ I, finrank k (LinearMap.ker (d i (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (LinearMap.finrank_range_add_finrank_ker _).symm
  omega

include d_ne hI in
theorem totD_finrank_range' : finrank k (LinearMap.range (totD I V d)) =
    ∑ i ∈ I, finrank k (LinearMap.range (d (i - 1) i)) := by
  have z1 : ∀ i, i ∉ I → finrank k (LinearMap.range (d i (i + 1))) = 0 := by
    intro i hi
    haveI := hI i hi
    rw [show d i (i + 1) = 0 from LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp]
    simp
  have z2 : ∀ i, i ∉ I → finrank k (LinearMap.range (d (i - 1) i)) = 0 := by
    intro i hi
    haveI := hI i hi
    exact finrank_zero_of_subsingleton
  rw [totD_finrank_range I V d d_ne hI,
    ← finsum_eq_sum_of_support_subset (s := I) (fun i => finrank k (LinearMap.range (d i (i + 1))))
      (fun i hi => by by_contra h; exact hi (z1 i h)),
    ← finsum_eq_sum_of_support_subset (s := I) (fun i => finrank k (LinearMap.range (d (i - 1) i)))
      (fun i hi => by by_contra h; exact hi (z2 i h))]
  refine finsum_eq_of_bijective (fun i : ℤ => i + 1) (Equiv.addRight (1 : ℤ)).bijective fun i => ?_
  have key : ∀ j, j = i → finrank k (LinearMap.range (d i (i + 1)))
      = finrank k (LinearMap.range (d j (i + 1))) := by rintro _ rfl; rfl
  exact key _ (by ring)

end family

end CarlssonFour
