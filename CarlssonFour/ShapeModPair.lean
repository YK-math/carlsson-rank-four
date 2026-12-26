module

public import CarlssonFour.Count
public import CarlssonFour.ShapeModAux

@[expose] public section

/-! Pairs of triangular matrices, their symmetries, and the counting lemma for them. -/

open Matrix

namespace CarlssonFour

universe u

set_option linter.unusedSectionVars false

section
variable {R : Type u} [CommRing R] {I : Ideal R} {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R}

theorem Good.symmS (h : Good R I n A B) : Good R I n B A where
  AB := h.BA
  BA := h.AB
  memA := h.memB
  memB := h.memA
  tors := h.tors.imp fun _ hN r hr => (hN r hr).symm
  rkA := h.rkB
  rkB := h.rkA
  rkAt := h.rkBt
  rkBt := h.rkAt
  len := h.len.symm
  lenT := h.lenT.symm

theorem Good.transposeS (h : Good R I n A B) : Good R I n Aᵀ Bᵀ where
  AB := by rw [← transpose_mul, h.BA, transpose_zero]
  BA := by rw [← transpose_mul, h.AB, transpose_zero]
  memA i j := h.memA j i
  memB i j := h.memB j i
  tors := by
    obtain ⟨N, hN⟩ := h.tors
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨⟨G, G', h1⟩, ⟨H, H', h2⟩⟩ := hN r hr
    refine ⟨⟨H'ᵀ, Hᵀ, ?_⟩, ⟨G'ᵀ, Gᵀ, ?_⟩⟩
    · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h2]; simp
    · rw [← transpose_mul, ← transpose_mul, ← transpose_add, add_comm, h1]; simp
  rkA := h.rkAt
  rkB := h.rkBt
  rkAt := h.rkA
  rkBt := h.rkB
  len := h.lenT
  lenT := h.len

variable (e : Fin (2 * n) ≃ Fin (2 * n))

theorem mem_ker_submatrix (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (x : Fin (2 * n) → R) :
    (A.submatrix e e).mulVecLin (x ∘ e) = (A.mulVecLin x) ∘ e := by
  ext i
  simp only [mulVecLin_apply, mulVec, dotProduct, submatrix_apply, Function.comp]
  exact Equiv.sum_comp e fun j => A (e i) j * x j

/-- kernels under reindexing -/
def kerSub (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    LinearMap.ker A.mulVecLin ≃ₗ[R] LinearMap.ker (A.submatrix e e).mulVecLin :=
  LinearEquiv.ofSubmodules (LinearEquiv.funCongrLeft R R e) _ _ (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : A.mulVecLin x = 0 := hx
      change (A.submatrix e e).mulVecLin (x ∘ e) = 0
      rw [mem_ker_submatrix, this]; rfl
    · intro hy
      refine ⟨y ∘ e.symm, ?_, ?_⟩
      · have h1 : (A.submatrix e e).mulVecLin ((y ∘ e.symm) ∘ e) = 0 := by
          rw [Function.comp_assoc, Equiv.symm_comp_self]; exact hy
        rw [mem_ker_submatrix] at h1
        change A.mulVecLin (y ∘ e.symm) = 0
        ext i
        simpa using congrFun h1 (e.symm i)
      · ext i; simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply])

theorem kerSub_apply (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (x) :
    ((kerSub e A x : _) : Fin (2 * n) → R) = (x : Fin (2 * n) → R) ∘ e := rfl

/-- homology under reindexing -/
theorem hgySub (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    Nonempty (Hgy A B ≃ₗ[R] Hgy (A.submatrix e e) (B.submatrix e e)) := by
  refine ⟨Submodule.Quotient.equiv _ _ (kerSub e A) ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    refine ⟨z ∘ e, ?_⟩
    rw [mem_ker_submatrix, hz]
    rfl
  · rintro ⟨z, hz⟩
    refine ⟨(kerSub e A).symm y, ⟨z ∘ e.symm, ?_⟩, by simp⟩
    have h1 : (B.submatrix e e).mulVecLin ((z ∘ e.symm) ∘ e) = y := by
      rw [Function.comp_assoc, Equiv.symm_comp_self]; exact hz
    rw [mem_ker_submatrix] at h1
    have h2 := kerSub_apply e A ((kerSub e A).symm y)
    rw [LinearEquiv.apply_symm_apply] at h2
    ext i
    have h3 := congrFun h1 (e.symm i)
    have h4 := congrFun h2 (e.symm i)
    simp only [Function.comp, Equiv.apply_symm_apply] at h3 h4
    rw [h3]
    exact h4

theorem Good.submatrixS (h : Good R I n A B) : Good R I n (A.submatrix e e) (B.submatrix e e) where
  AB := by rw [submatrix_mul_equiv, h.AB]; rfl
  BA := by rw [submatrix_mul_equiv, h.BA]; rfl
  memA i j := h.memA _ _
  memB i j := h.memB _ _
  tors := by
    obtain ⟨N, hN⟩ := h.tors
    refine ⟨N, fun r hr => ?_⟩
    obtain ⟨⟨G, G', h1⟩, ⟨H, H', h2⟩⟩ := hN r hr
    have h3 : (r • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R)).submatrix e e = r • 1 := by
      ext i j; simp [Matrix.one_apply]
    refine ⟨⟨G.submatrix e e, G'.submatrix e e, ?_⟩, ⟨H.submatrix e e, H'.submatrix e e, ?_⟩⟩
    · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← h3, ← h1]; rfl
    · rw [submatrix_mul_equiv, submatrix_mul_equiv, ← h3, ← h2]; rfl
  rkA := by rw [← (kerSub e A).finrank_eq, h.rkA]
  rkB := by rw [← (kerSub e B).finrank_eq, h.rkB]
  rkAt := by rw [transpose_submatrix, ← (kerSub e Aᵀ).finrank_eq, h.rkAt]
  rkBt := by rw [transpose_submatrix, ← (kerSub e Bᵀ).finrank_eq, h.rkBt]
  len := by
    rw [← (hgySub e A B).some.length_eq, ← (hgySub e B A).some.length_eq, h.len]
  lenT := by
    rw [transpose_submatrix, transpose_submatrix, ← (hgySub e Aᵀ Bᵀ).some.length_eq,
      ← (hgySub e Bᵀ Aᵀ).some.length_eq, h.lenT]

/-- transpose with reversed indices -/
def TR {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  Aᵀ.submatrix Fin.rev Fin.rev

theorem TR_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (i j) : TR A i j = A j.rev i.rev := rfl

theorem TR_TR {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : TR (TR A) = A := by
  ext i j; simp [TR_apply]

end

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- a good pair of strictly upper triangular matrices -/
structure Pr (n : ℕ) (A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : Prop where
  good : Good R (IsLocalRing.maximalIdeal R) n A B
  upA : ∀ i j, j ≤ i → A i j = 0
  upB : ∀ i j, j ≤ i → B i j = 0

/-- `b` unimodular cocycles -/
def Cyc {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (b : ℕ) : Prop :=
  ∃ (ρ : Matrix (Fin b) (Fin N) R) (σ : Matrix (Fin N) (Fin b) R), ρ * A = 0 ∧ ρ * σ = 1

/-- `b` unimodular cycles -/
def CoCyc {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (b : ℕ) : Prop :=
  ∃ (X : Matrix (Fin N) (Fin b) R) (Y : Matrix (Fin b) (Fin N) R), A * X = 0 ∧ Y * X = 1

theorem CoCyc.cyc {N : ℕ} {A : Matrix (Fin N) (Fin N) R} {b : ℕ} (h : CoCyc A b) :
    Cyc (TR A) b := by
  obtain ⟨X, Y, h1, h2⟩ := h
  refine ⟨Xᵀ.submatrix id Fin.revPerm, Yᵀ.submatrix Fin.revPerm id, ?_, ?_⟩
  · have : TR A = Aᵀ.submatrix Fin.revPerm Fin.revPerm := rfl
    rw [this, submatrix_mul_equiv, ← transpose_mul, h1]; rfl
  · rw [submatrix_mul_equiv, ← transpose_mul, h2]; simp

theorem coCyc_cols {N : ℕ} {A : Matrix (Fin N) (Fin N) R} {b : ℕ} (hb : b ≤ N)
    (h : ∀ i j : Fin N, (j : ℕ) < b → A i j = 0) : CoCyc A b := by
  refine ⟨(1 : Matrix (Fin N) (Fin N) R).submatrix id (Fin.castLE hb),
    (1 : Matrix (Fin N) (Fin N) R).submatrix (Fin.castLE hb) id, ?_, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h i (Fin.castLE hb j) (by simp)
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]

theorem cyc_rows {N : ℕ} {A : Matrix (Fin N) (Fin N) R} {b : ℕ} (hb : b ≤ N)
    (h : ∀ i j : Fin N, N ≤ (i : ℕ) + b → A i j = 0) : Cyc A b := by
  rw [← TR_TR A]
  refine (coCyc_cols hb fun i j hj => ?_).cyc
  rw [TR_apply]
  refine h _ _ ?_
  rw [Fin.val_rev]; omega

namespace Pr
variable {n : ℕ} {A B : Matrix (Fin (2 * n)) (Fin (2 * n)) R}

theorem symm (h : Pr n A B) : Pr n B A := ⟨h.good.symmS, h.upB, h.upA⟩

theorem tr (h : Pr n A B) : Pr n (TR A) (TR B) :=
  ⟨h.good.transposeS.submatrixS Fin.revPerm,
    fun _ _ hij => h.upA _ _ (Fin.rev_le_rev.2 hij), fun _ _ hij => h.upB _ _ (Fin.rev_le_rev.2 hij)⟩

theorem Im_le_FF (h : Pr n A B) (j : ℕ) : Im A (j + 1) ≤ FF R (2 * n) j :=
  Im_le _ fun i hi l hl => h.upA l i (Fin.le_def.2 (by omega))

theorem Im_le_ker (h : Pr n A B) (j : ℕ) : Im A j ≤ LinearMap.ker B.mulVecLin := by
  rintro _ ⟨x, _, rfl⟩
  have : B.mulVecLin (A.mulVecLin x) = (B * A).mulVecLin x := by simp
  rw [LinearMap.mem_ker, this, h.good.BA]; simp

theorem Im_le_Kf (h : Pr n A B) (j : ℕ) : Im A (j + 1) ≤ Kf B j :=
  le_inf (h.Im_le_FF j) (h.Im_le_ker _)

theorem cyc_one (h : Pr n A B) (hn : 1 ≤ n) : Cyc A 1 :=
  cyc_rows (by omega) fun i j hi => h.upA _ _ (Fin.le_def.2 (by omega))

theorem FF_one_le (h : Pr n A B) : FF R (2 * n) 1 ≤ LinearMap.ker B.mulVecLin := by
  refine FF_le fun i hi => ?_
  rw [LinearMap.mem_ker, mulVec_single']
  ext l
  exact h.upB _ _ (Fin.le_def.2 (by omega))

theorem count [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] (hR : RingHyp R (IsLocalRing.maximalIdeal R))
    (h : Pr n A B) (hn : 1 ≤ n) {j b : ℕ} (hj : j ≤ 2 * n) (U : Submodule R (Fin (2 * n) → R))
    (hU : Module.Free R U) (hUB : U ≤ LinearMap.ker B.mulVecLin) (h1 : FF R (2 * n) 1 ≤ U)
    (hA : Im A j ≤ U) (hb : Cyc A b) : j + b + 3 ≤ n + Module.finrank R U := by
  obtain ⟨ρ, σ, h2, h3⟩ := hb
  refine CarlssonFour.count hR h.good (Fin.castLE hj) (Fin.castLE_injective hj) U hUB ?_
    (fun i => hA (col_mem_Im A (by simp))) ρ h2 σ h3
  intro h4
  have h5 : Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (1 : R) ∈ U :=
    h1 (single_mem_FF (by simp) 1)
  obtain ⟨x, hx⟩ := h4 h5
  have h6 := congrFun hx ⟨0, by omega⟩
  rw [Pi.single_eq_same] at h6
  have h7 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← h6, mulVecLin_apply]
    change ∑ l, A ⟨0, _⟩ l * x l ∈ _
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (h.good.memA _ _)
  exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal R).ne_top h7

end Pr

end CarlssonFour
