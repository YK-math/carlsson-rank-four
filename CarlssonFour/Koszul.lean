module

public import CarlssonFour.KoszulCore

@[expose] public section

/-! Section 6. -/

open Matrix

namespace CarlssonFour

universe u

namespace Ksz

lemma mem_mm_iff {K : Type u} [Field K] (a : S K) :
    a ∈ mm K ↔ MvPolynomial.constantCoeff a = 0 := by
  constructor
  · intro h
    have : mm K ≤ RingHom.ker (MvPolynomial.constantCoeff : S K →+* K) := by
      rw [mm, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    exact this h
  · intro h
    rw [mm, ← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hc
    push Not at hc
    have : m = 0 := by ext i; exact hc i trivial
    subst this
    exact (MvPolynomial.mem_support_iff.1 hm) h

lemma count {K : Type u} [Field K]
    (ψ : (((S K × S K) × (Fin 4 → S K × S K)) × (Fin 6 → S K × S K)) × (Fin 4 → S K × S K)
      →ₗ[S K] (Fin 14 → S K) × (Fin 14 → S K))
    (h : ∀ l, ψ l ∈ N (mm K) _ → l ∈ N (mm K) _) : False := by
  let C : K →ₗ[K] S K := Algebra.linearMap K (S K)
  let C2 : K × K →ₗ[K] S K × S K := C.prodMap C
  let cl := ((C2.prodMap (C2.compLeft (Fin 4))).prodMap (C2.compLeft (Fin 6))).prodMap
    (C2.compLeft (Fin 4))
  let cc : S K →ₗ[K] K := (MvPolynomial.aeval (0 : Fin 4 → K)).toLinearMap
  have hcc (a : S K) : cc a = 0 ↔ a ∈ mm K := by
    rw [mem_mm_iff]
    simp [cc, MvPolynomial.aeval_zero]
  have hC (a : K) (h : C a ∈ mm K) : a = 0 := by
    rw [mem_mm_iff] at h
    simpa [C, MvPolynomial.algebraMap_eq] using h
  have hC2 (a : K × K) (h : C2 a ∈ N (mm K) (S K × S K)) : a = 0 := by
    rw [N_prod] at h
    exact Prod.ext (hC _ (N_self.1 h.1)) (hC _ (N_self.1 h.2))
  let Θ := (cc.compLeft (Fin 14)).prodMap (cc.compLeft (Fin 14)) ∘ₗ ψ.restrictScalars K ∘ₗ cl
  have hi : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ψ (cl x) ∈ N (mm K) _ := by
      rw [N_prod, N_pi, N_pi]
      exact ⟨fun i => N_self.2 ((hcc _).1 (congrFun (congrArg Prod.fst hx) i)),
        fun i => N_self.2 ((hcc _).1 (congrFun (congrArg Prod.snd hx) i))⟩
    have h2 := h _ h1
    simp only [N_prod, N_pi] at h2
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2
    refine Prod.ext (Prod.ext (Prod.ext (hC2 _ ?_) (funext fun i => hC2 _ ?_))
      (funext fun i => hC2 _ ?_)) (funext fun i => hC2 _ ?_)
    · exact N_prod.2 a
    · exact N_prod.2 (b i)
    · exact N_prod.2 (c i)
    · exact N_prod.2 (d i)
  have := LinearMap.finrank_le_finrank_of_injective hi
  simp [Module.finrank_prod, Module.finrank_pi_fintype] at this

end Ksz

open Ksz in
/-- Section 6 -/
theorem koszul {K : Type u} [Field K] (A B : Matrix (Fin 14) (Fin 14) (S K))
  (AB : A * B = 0) (BA : B * A = 0) (memA : ∀ i j, A i j ∈ mm K) (memB : ∀ i j, B i j ∈ mm K)
  (colA : ∀ i, A i 0 = 0) (colB : ∀ i, B i 0 = 0) (rowA : ∀ j, A 13 j = 0) (rowB : ∀ j, B 13 j = 0)
  (f : Fin 4 → S K) (tors : ∃ N, mm K ^ N ≤ Ideal.span (Set.range f))
  (hA : ∀ a : S K, a • (Pi.single 0 1 : Fin 14 → S K) ∈ LinearMap.range A.mulVecLin ↔
      a ∈ Ideal.span (Set.range f))
  (hB : ∀ a : S K, a • (Pi.single 0 1 : Fin 14 → S K) ∈ LinearMap.range B.mulVecLin ↔
      a ∈ Ideal.span (Set.range f))
  (kB : LinearMap.ker B.mulVecLin = LinearMap.range A.mulVecLin ⊔ Submodule.span (S K) {Pi.single 0 1})
  (kA : LinearMap.ker A.mulVecLin = LinearMap.range B.mulVecLin ⊔ Submodule.span (S K) {Pi.single 0 1}) :
  False := by
  have mv (M : Matrix (Fin 14) (Fin 14) (S K)) (hM : ∀ i j, M i j ∈ mm K) (x : Fin 14 → S K) (i) :
      M.mulVecLin x i ∈ mm K := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (hM i j)
  have m0 (M : Matrix (Fin 14) (Fin 14) (S K)) (hM : ∀ i, M i 0 = 0) (a : S K) :
      M.mulVecLin (a • Pi.single 0 1) = 0 := by
    rw [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    ext i; simp [hM]
  have m13 (M : Matrix (Fin 14) (Fin 14) (S K)) (hM : ∀ i, M 13 i = 0) (x : Fin 14 → S K) :
      M.mulVecLin x 13 = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp [hM]
  have mm2 (M M' : Matrix (Fin 14) (Fin 14) (S K)) (hM : M * M' = 0) (x : Fin 14 → S K) :
      M.mulVecLin (M'.mulVecLin x) = 0 := by
    simp [hM]
  have hf (i) : f i ∈ mm K := by
    obtain ⟨x, hx⟩ := (hA (f i)).2 (Ideal.subset_span ⟨i, rfl⟩)
    have := mv A memA x 0
    rw [hx] at this
    simpa using this
  have h0 : ∃ a, f a ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := tors
    have e : Ideal.span (Set.range f) = ⊥ := by
      rw [Ideal.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact hc i
    rw [e, le_bot_iff] at hn
    exact mm_ne_bot K (eq_zero_of_pow_eq_zero (n := n) hn)
  have hR (k) (hk : k ≤ 4) : Dep (mm K) k (S K) := fun L _ _ _ hL i hi =>
    dep_S K L hL i (lt_of_lt_of_le hi hk)
  have EV : Ex f (S K × S K) := exact_all f _ (mm_ne_bot K) hR h0 tors
  have EW : Ex f ((S K × S K) →ₗ[S K] (S K × S K)) := exact_all f _ (mm_ne_bot K) hR h0 tors
  let D : (Fin 14 → S K) × (Fin 14 → S K) →ₗ[S K] (Fin 14 → S K) × (Fin 14 → S K) :=
    (B.mulVecLin ∘ₗ LinearMap.snd _ _ _).prod (A.mulVecLin ∘ₗ LinearMap.fst _ _ _)
  let e0 : S K →ₗ[S K] (Fin 14 → S K) := LinearMap.toSpanSingleton _ _ (Pi.single 0 1)
  let u : S K × S K →ₗ[S K] (Fin 14 → S K) × (Fin 14 → S K) := e0.prodMap e0
  let pr : (Fin 14 → S K) →ₗ[S K] S K := LinearMap.proj 13
  let lam : (Fin 14 → S K) × (Fin 14 → S K) →ₗ[S K] S K × S K := pr.prodMap pr
  have hd1 (l : S K × S K) : (∃ l', l = d1 f _ l') ↔
      l.1 ∈ Ideal.span (Set.range f) ∧ l.2 ∈ Ideal.span (Set.range f) := by
    simp only [Ideal.mem_span_range_iff_exists_fun, Fin.sum_univ_four]
    constructor
    · rintro ⟨l', rfl⟩
      exact ⟨⟨fun i => (l' i).1, by simp [d1, mul_comm]⟩, ⟨fun i => (l' i).2, by simp [d1, mul_comm]⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨fun i => (a i, b i), Prod.ext ?_ ?_⟩
      · rw [← ha]; simp [d1, mul_comm]
      · rw [← hb]; simp [d1, mul_comm]
  obtain ⟨ψ, hψ⟩ := core f (I := mm K) (V := S K × S K) (P := (Fin 14 → S K) × (Fin 14 → S K))
    hf EV EW (fun M _ _ _ D => acyc_mm D) D u
    { sq := fun x => Prod.ext (mm2 _ _ BA _) (mm2 _ _ AB _)
      cyc := fun l => Prod.ext (m0 B colB l.2) (m0 A colA l.1)
      gen := by
        rintro ⟨x, y⟩ h
        have hy : y ∈ LinearMap.ker B.mulVecLin := congrArg Prod.fst h
        have hx : x ∈ LinearMap.ker A.mulVecLin := congrArg Prod.snd h
        rw [kB, Submodule.mem_sup] at hy
        rw [kA, Submodule.mem_sup] at hx
        obtain ⟨_, ⟨y', rfl⟩, _, hb, ey⟩ := hy
        obtain ⟨_, ⟨x', rfl⟩, _, ha, ex⟩ := hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hb
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ha
        exact ⟨(y', x'), (a, b), Prod.ext ex.symm ey.symm⟩ }
    (fun x => N_prod.2 ⟨N_pi.2 fun i => N_self.2 (mv B memB _ i),
      N_pi.2 fun i => N_self.2 (mv A memA _ i)⟩)
    (fun v hv => by
      rw [N_prod, N_pi, N_pi] at hv
      have h1 := N_self.1 (hv.1 0)
      have h2 := N_self.1 (hv.2 0)
      simp [u, e0] at h1 h2
      exact N_prod.2 ⟨N_self.2 h1, N_self.2 h2⟩)
    lam (fun x => Prod.ext (m13 B rowB _) (m13 A rowA _))
    (fun v => by ext <;> simp [lam, pr, u, e0])
    (fun v => ⟨(Pi.single 13 v.1, Pi.single 13 v.2), by ext <;> simp [lam, pr]⟩)
    (fun l => by
      rw [hd1, ← hA l.2, ← hB l.1]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨⟨y.2, (congrArg Prod.fst hy).symm⟩, ⟨y.1, (congrArg Prod.snd hy).symm⟩⟩
      · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
        exact ⟨(x, y), Prod.ext hy.symm hx.symm⟩)
  exact count ψ hψ

end CarlssonFour
