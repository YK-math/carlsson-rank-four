module

public import CarlssonFour.Defs

@[expose] public section

/-! Abstract lemmas on one endomorphism, used in `Jordan.lean`. -/

open Matrix Polynomial

namespace CarlssonFour

universe u

section len
variable {R : Type u} [CommRing R] {X Y : Type u} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- length of `P / (N ∩ P)` -/
noncomputable def qlen (N P : Submodule R X) : ℕ∞ :=
  Module.length R (P ⧸ N.comap P.subtype)

theorem qlen_transport (g : X →ₗ[R] Y) {N P : Submodule R X} {N' P' : Submodule R Y}
    (h1 : ∀ x ∈ P, g x ∈ P') (h2 : ∀ y ∈ P', ∃ x ∈ P, y - g x ∈ N')
    (h3 : ∀ x ∈ P, (g x ∈ N' ↔ x ∈ N)) : qlen N P = qlen N' P' := by
  let f : P →ₗ[R] (P' ⧸ N'.comap P'.subtype) :=
    (Submodule.mkQ _).comp ((g.comp P.subtype).codRestrict P' (fun x => h1 x x.2))
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx, hxy⟩ := h2 y y.2
    refine ⟨⟨x, hx⟩, ?_⟩
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact hxy
  have hk : LinearMap.ker f = N.comap P.subtype := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact h3 x x.2
  unfold qlen
  rw [← (f.quotKerEquivOfSurjective hf).length_eq, hk]

theorem qlen_add {N₁ N₂ N₃ : Submodule R X} (h12 : N₁ ≤ N₂) (h23 : N₂ ≤ N₃) :
    qlen N₁ N₃ = qlen N₁ N₂ + qlen N₂ N₃ := by
  have hle : N₁.comap N₃.subtype ≤ N₂.comap N₃.subtype := Submodule.comap_mono h12
  let f : (N₂ ⧸ N₁.comap N₂.subtype) →ₗ[R] (N₃ ⧸ N₁.comap N₃.subtype) :=
    Submodule.mapQ _ _ (Submodule.inclusion h23) (fun x hx => hx)
  let g : (N₃ ⧸ N₁.comap N₃.subtype) →ₗ[R] (N₃ ⧸ N₂.comap N₃.subtype) :=
    Submodule.mapQ _ _ LinearMap.id hle
  refine Module.length_eq_add_of_exact f g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hz' : (Submodule.Quotient.mk (Submodule.inclusion h23 y) :
        N₃ ⧸ N₁.comap N₃.subtype) = 0 := hz
    have h := (Submodule.Quotient.mk_eq_zero (N₁.comap N₃.subtype)).1 hz'
    exact (Submodule.Quotient.mk_eq_zero (N₁.comap N₂.subtype)).2 h
  · intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    constructor
    · intro hz
      have hz' : (Submodule.Quotient.mk y : N₃ ⧸ N₂.comap N₃.subtype) = 0 := hz
      have hy : (y : X) ∈ N₂ := (Submodule.Quotient.mk_eq_zero (N₂.comap N₃.subtype)).1 hz'
      exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).2 w.2

theorem qlen_self (N : Submodule R X) : qlen N N = 0 := by
  unfold qlen
  rw [Module.length_eq_zero_iff]
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact (Submodule.Quotient.eq _).2 (a - b).2

theorem qlen_end (z : Module.End R X) (k : ℕ) :
    qlen (LinearMap.ker z ⊓ LinearMap.range (z ^ k)) (LinearMap.ker z) =
      qlen (LinearMap.range z) (LinearMap.ker (z ^ k) ⊔ LinearMap.range z) := by
  induction k with
  | zero =>
    have h1 : LinearMap.ker z ⊓ LinearMap.range (z ^ 0) = LinearMap.ker z := by
      ext x; simp
    have h2 : LinearMap.ker (z ^ 0) ⊔ LinearMap.range z = LinearMap.range z := by
      simp [Module.End.one_eq_id]
    rw [h1, h2, qlen_self, qlen_self]
  | succ k ih =>
    have hr : LinearMap.range (z ^ (k + 1)) ≤ LinearMap.range (z ^ k) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨z y, by rw [pow_succ]; rfl⟩
    have hk : LinearMap.ker (z ^ k) ≤ LinearMap.ker (z ^ (k + 1)) := by
      intro y hy
      rw [LinearMap.mem_ker] at hy ⊢
      rw [pow_succ', mul_apply_eq_comp, hy, map_zero]
    rw [qlen_add (inf_le_inf_left _ hr) inf_le_left, ih,
      qlen_add (le_sup_right : _ ≤ LinearMap.ker (z ^ k) ⊔ LinearMap.range z)
        (sup_le_sup_right hk _), add_comm]
    congr 1
    trans qlen (LinearMap.ker (z ^ k) ⊔ LinearMap.range z) (LinearMap.ker (z ^ (k + 1)))
    · symm
      refine qlen_transport (z ^ k) ?_ ?_ ?_
      · intro x hx
        refine ⟨?_, x, rfl⟩
        have := LinearMap.mem_ker.1 hx
        rw [pow_succ'] at this
        exact this
      · rintro _ ⟨hy, x, rfl⟩
        refine ⟨x, ?_, by simp⟩
        rw [LinearMap.mem_ker, pow_succ']
        exact hy
      · intro x hx
        constructor
        · rintro ⟨-, y, hy⟩
          have : x = (x - z y) + z y := by abel
          rw [this]
          refine Submodule.add_mem_sup ?_ ⟨y, rfl⟩
          rw [LinearMap.mem_ker, map_sub, ← hy, pow_succ]
          simp
        · intro h
          obtain ⟨a, ha, b, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
          have e : (z ^ k) (a + z y) = (z ^ (k + 1)) y := by
            rw [map_add, LinearMap.mem_ker.1 ha, zero_add, pow_succ]; rfl
          refine ⟨?_, y, e.symm⟩
          have := LinearMap.mem_ker.1 hx
          rw [pow_succ'] at this
          exact this
    · refine qlen_transport LinearMap.id ?_ ?_ ?_
      · intro x hx; exact Submodule.mem_sup_left hx
      · intro y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
        exact ⟨a, ha, by simpa using Submodule.mem_sup_right hb⟩
      · intro x _; rfl

theorem qlen_nilp (z : Module.End R X) {p : ℕ} (hp : 1 ≤ p) (hz : z ^ p = 0) :
    qlen (LinearMap.range (z ^ (p - 1))) (LinearMap.ker z) =
      qlen (LinearMap.range z) (LinearMap.ker (z ^ (p - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have h := qlen_end z k
  have h1 : LinearMap.range (z ^ k) ≤ LinearMap.ker z := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', hz]; rfl
  have h2 : LinearMap.range z ≤ LinearMap.ker (z ^ k) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, hz]; rfl
  rw [inf_eq_right.2 h1, sup_eq_left.2 h2] at h
  simpa using h

end len

section rk
variable {R : Type u} [CommRing R] [IsDomain R] {X Y : Type u} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

theorem rank_ker_pow_le (z : Module.End R X) (k : ℕ) :
    Module.rank R (LinearMap.ker (z ^ k)) ≤ k * Module.rank R (LinearMap.ker z) := by
  induction k with
  | zero =>
    have : LinearMap.ker (z ^ 0) = ⊥ := by simp [Module.End.one_eq_id]
    rw [this]; simp
  | succ k ih =>
    let f : LinearMap.ker (z ^ (k + 1)) →ₗ[R] LinearMap.ker z :=
      ((z ^ k).comp (LinearMap.ker (z ^ (k + 1))).subtype).codRestrict _ (fun x => by
        have h : (z ^ (k + 1)) (x : X) = 0 := x.2
        have e : z ^ (k + 1) = z * z ^ k := pow_succ' z k
        exact (congrArg (fun w : Module.End R X => w (x : X)) e).symm.trans h)
    rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
    push_cast
    rw [add_mul, one_mul]
    refine add_le_add (le_trans ?_ ih) (Submodule.rank_le _)
    let g : LinearMap.ker f →ₗ[R] LinearMap.ker (z ^ k) :=
      ((LinearMap.ker (z ^ (k + 1))).subtype.comp (LinearMap.ker f).subtype).codRestrict _
        (fun x => congrArg Subtype.val (LinearMap.mem_ker.1 x.2))
    refine LinearMap.rank_le_of_injective g ?_
    intro a b h
    exact Subtype.ext (Subtype.ext (show ((g a : LinearMap.ker (z ^ k)) : X) = g b from congrArg Subtype.val h))

theorem finrank_le_nilp [Module.Finite R X] (z : Module.End R X) {p : ℕ} (hz : z ^ p = 0) :
    Module.finrank R X ≤ p * Module.finrank R (LinearMap.ker z) := by
  have h := rank_ker_pow_le z p
  have hf : Module.rank R (LinearMap.ker z) < Cardinal.aleph0 :=
    (Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 R X)
  rw [hz, LinearMap.ker_zero, rank_top] at h
  have := Cardinal.toNat_le_toNat h (Cardinal.mul_lt_aleph0 (Cardinal.natCast_lt_aleph0) hf)
  simpa [Module.finrank] using this


end rk
end CarlssonFour
