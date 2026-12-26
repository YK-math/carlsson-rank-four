module

public import CarlssonFour.Homol

@[expose] public section

/-! Koszul complex on four elements with coefficients in a module. -/

namespace CarlssonFour
namespace Ksz

universe u

section
variable {R : Type u} [CommRing R] (f : Fin 4 → R) (V : Type u) [AddCommGroup V] [Module R V]

def d1 : (Fin 4 → V) →ₗ[R] V where
  toFun v := f 0 • v 0 + f 1 • v 1 + f 2 • v 2 + f 3 • v 3
  map_add' x y := by simp only [Pi.add_apply]; module
  map_smul' x y := by simp only [Pi.smul_apply, RingHom.id_apply]; module

def d2 : (Fin 6 → V) →ₗ[R] (Fin 4 → V) where
  toFun w := ![-(f 1 • w 0) - f 2 • w 1 - f 3 • w 2, f 0 • w 0 - f 2 • w 3 - f 3 • w 4,
    f 0 • w 1 + f 1 • w 3 - f 3 • w 5, f 0 • w 2 + f 1 • w 4 + f 2 • w 5]
  map_add' x y := by ext i; fin_cases i <;> simp <;> module
  map_smul' x y := by ext i; fin_cases i <;> simp <;> module

def d3 : (Fin 4 → V) →ₗ[R] (Fin 6 → V) where
  toFun t := ![f 2 • t 0 + f 3 • t 1, -(f 1 • t 0) + f 3 • t 2, -(f 1 • t 1) - f 2 • t 2,
    f 0 • t 0 + f 3 • t 3, f 0 • t 1 - f 2 • t 3, f 0 • t 2 + f 1 • t 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> module
  map_smul' x y := by ext i; fin_cases i <;> simp <;> module

def d4 : V →ₗ[R] (Fin 4 → V) where
  toFun s := ![-(f 3 • s), f 2 • s, -(f 1 • s), f 0 • s]
  map_add' x y := by ext i; fin_cases i <;> simp <;> module
  map_smul' x y := by ext i; fin_cases i <;> simp <;> module

variable {V}

lemma d1_d2 (w : Fin 6 → V) : d1 f V (d2 f V w) = 0 := by
  simp [d1, d2]; module
lemma d2_d3 (w : Fin 4 → V) : d2 f V (d3 f V w) = 0 := by
  ext i; fin_cases i <;> simp [d2, d3] <;> module
lemma d3_d4 (w : V) : d3 f V (d4 f V w) = 0 := by
  ext i; fin_cases i <;> simp [d3, d4] <;> module

lemma kill1 (v : Fin 4 → V) (h : d1 f V v = 0) (a : Fin 4) :
    f a • v ∈ LinearMap.range (d2 f V) := by
  simp only [d1, LinearMap.coe_mk, AddHom.coe_mk] at h
  have h' (i : Fin 4) : f i • v i = f i • v i - (f 0 • v 0 + f 1 • v 1 + f 2 • v 2 + f 3 • v 3) := by
    rw [h, sub_zero]
  fin_cases a
  · refine ⟨![v 1, v 2, v 3, 0, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [d2]
    rw [h']; module
  · refine ⟨![-v 0, 0, 0, v 2, v 3, 0], ?_⟩
    ext i; fin_cases i <;> simp [d2]
    rw [h']; module
  · refine ⟨![0, -v 0, 0, -v 1, 0, v 3], ?_⟩
    ext i; fin_cases i <;> simp [d2]
    rw [h']; module
  · refine ⟨![0, 0, -v 0, 0, -v 1, -v 2], ?_⟩
    ext i; fin_cases i <;> simp [d2]
    rw [h']; module

lemma kill2 (w : Fin 6 → V) (h : d2 f V w = 0) (a : Fin 4) :
    f a • w ∈ LinearMap.range (d3 f V) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [d2] at h0 h1 h2 h3
  fin_cases a
  · refine ⟨![w 3, w 4, w 5, 0], ?_⟩
    ext i; fin_cases i <;> simp [d3]
    · linear_combination (norm := module) (-1 : R) • h1
    · linear_combination (norm := module) (-1 : R) • h2
    · linear_combination (norm := module) (-1 : R) • h3
  · refine ⟨![-w 1, -w 2, 0, w 5], ?_⟩
    ext i; fin_cases i <;> simp [d3]
    · linear_combination (norm := module) (1 : R) • h0
    · linear_combination (norm := module) (-1 : R) • h2
    · linear_combination (norm := module) (-1 : R) • h3
  · refine ⟨![w 0, 0, -w 2, -w 4], ?_⟩
    ext i; fin_cases i <;> simp [d3]
    · linear_combination (norm := module) (1 : R) • h0
    · linear_combination (norm := module) (1 : R) • h1
    · linear_combination (norm := module) (-1 : R) • h3
  · refine ⟨![0, w 0, w 1, w 3], ?_⟩
    ext i; fin_cases i <;> simp [d3]
    · linear_combination (norm := module) (1 : R) • h0
    · linear_combination (norm := module) (1 : R) • h1
    · linear_combination (norm := module) (1 : R) • h2

lemma kill3 (t : Fin 4 → V) (h : d3 f V t = 0) (a : Fin 4) :
    f a • t ∈ LinearMap.range (d4 f V) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [d3] at h0 h1 h2 h3 h4 h5
  fin_cases a
  · refine ⟨t 3, ?_⟩
    ext i; fin_cases i <;> simp [d4]
    · linear_combination (norm := module) (-1 : R) • h3
    · linear_combination (norm := module) (-1 : R) • h4
    · linear_combination (norm := module) (-1 : R) • h5
  · refine ⟨-t 2, ?_⟩
    ext i; fin_cases i <;> simp [d4]
    · linear_combination (norm := module) (1 : R) • h1
    · linear_combination (norm := module) (1 : R) • h2
    · linear_combination (norm := module) (-1 : R) • h5
  · refine ⟨t 1, ?_⟩
    ext i; fin_cases i <;> simp [d4]
    · linear_combination (norm := module) (-1 : R) • h0
    · linear_combination (norm := module) (1 : R) • h2
    · linear_combination (norm := module) (1 : R) • h4
  · refine ⟨-t 0, ?_⟩
    ext i; fin_cases i <;> simp [d4]
    · linear_combination (norm := module) (-1 : R) • h0
    · linear_combination (norm := module) (-1 : R) • h1
    · linear_combination (norm := module) (-1 : R) • h3
end

section
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}

lemma dep_congr {k : ℕ} (hR : Dep I k R) {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (h : Dep I k X) : Dep I k Y :=
  Dep.mid (T := PUnit.{u+1}) e.toLinearMap 0 e.injective (fun _ => ⟨0, Subsingleton.elim _ _⟩)
    (by rw [LinearMap.ker_zero]; exact LinearEquiv.range e) h (Dep.free hR _)

lemma dep_range {k : ℕ} {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (g : X →ₗ[R] Y) (hX : Dep I k X)
    (h : Dep I (k + 1) (LinearMap.ker g)) : Dep I k (LinearMap.range g) :=
  Dep.quot (LinearMap.ker g).subtype g.rangeRestrict (Submodule.injective_subtype _)
    g.surjective_rangeRestrict (by simp) h hX

lemma exact_of_kill [IsDomain R] (hI : I ≠ ⊥) (hR : Dep I 2 R) {X Y T : Type u}
    [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup T] [Module R T] [Module.IsTorsionFree R Y]
    [Module.Finite R Y] (g : X →ₗ[R] Y) (g' : Y →ₗ[R] T) (hg : ∀ x, g' (g x) = 0)
    (hd : Dep I 2 (LinearMap.range g)) (f : Fin 4 → R) (hf : ∃ N, I ^ N ≤ Ideal.span (Set.range f))
    (hk : ∀ y, g' y = 0 → ∀ a, f a • y ∈ LinearMap.range g) :
    LinearMap.ker g' = LinearMap.range g := by
  have hle : LinearMap.range g ≤ LinearMap.ker g' := by
    rintro _ ⟨x, rfl⟩; exact hg x
  refine le_antisymm ?_ hle
  have := Dep.eq_top (Y := LinearMap.ker g') hI ((LinearMap.range g).submoduleOf (LinearMap.ker g'))
    (dep_congr hR (Submodule.submoduleOfEquivOfLe hle).symm hd) ?_
  · intro y hy
    have h1 : (⟨y, hy⟩ : LinearMap.ker g') ∈ (LinearMap.range g).submoduleOf (LinearMap.ker g') := by
      rw [this]; trivial
    exact h1
  · obtain ⟨N, hN⟩ := hf
    refine ⟨N, fun r hr x => ?_⟩
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change r • y ∈ LinearMap.range g
    have hr' := hN hr
    clear hr
    induction hr' using Submodule.span_induction with
    | mem x h => obtain ⟨a, rfl⟩ := h; exact hk y hy a
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul a b _ hb => rw [smul_assoc]; exact Submodule.smul_mem _ _ hb

variable (f : Fin 4 → R) (V : Type u) [AddCommGroup V] [Module R V]
/-- Exactness of the Koszul complex. -/
theorem exact_all [IsDomain R] (hI : I ≠ ⊥) (hR : ∀ k ≤ 4, Dep I k R) [Module.Free R V]
    [Module.Finite R V] [Module.IsTorsionFree R V] (h0 : ∃ a, f a ≠ 0)
    (hf : ∃ N, I ^ N ≤ Ideal.span (Set.range f)) :
    LinearMap.ker (d4 f V) = ⊥ ∧ LinearMap.ker (d3 f V) = LinearMap.range (d4 f V) ∧
    LinearMap.ker (d2 f V) = LinearMap.range (d3 f V) ∧
    LinearMap.ker (d1 f V) = LinearMap.range (d2 f V) := by
  have hF (k) (hk : k ≤ 4) (n : ℕ) : Dep I k (Fin n → V) := Dep.free (hR k hk) _
  have e4 : LinearMap.ker (d4 f V) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨a, ha⟩ := h0
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [d4] at h0 h1 h2 h3
    fin_cases a <;> simp at ha <;> simp_all
  have fr : Module.Free R (LinearMap.range (d4 f V)) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective (d4 f V) (LinearMap.ker_eq_bot.1 e4))
  have r4 (k) (hk : k ≤ 4) : Dep I k (LinearMap.range (d4 f V)) := Dep.free (hR k hk) _
  have e3 := exact_of_kill hI (hR 2 (by norm_num)) (d4 f V) (d3 f V) (d3_d4 f)
    (r4 2 (by norm_num)) f hf (kill3 f)
  have r3 : Dep I 3 (LinearMap.range (d3 f V)) :=
    dep_range _ (hF 3 (by norm_num) 4) (by rw [e3]; exact r4 4 le_rfl)
  have r3' : Dep I 2 (LinearMap.range (d3 f V)) :=
    dep_range _ (hF 2 (by norm_num) 4) (by rw [e3]; exact r4 3 (by norm_num))
  have e2 := exact_of_kill hI (hR 2 (by norm_num)) (d3 f V) (d2 f V) (d2_d3 f)
    r3' f hf (kill2 f)
  have r2 : Dep I 2 (LinearMap.range (d2 f V)) :=
    dep_range _ (hF 2 (by norm_num) 6) (by rw [e2]; exact r3)
  exact ⟨e4, e3, e2, exact_of_kill hI (hR 2 (by norm_num)) (d2 f V) (d1 f V) (d1_d2 f)
    r2 f hf (kill1 f)⟩

example [IsDomain R] : Module.IsTorsionFree R ((R × R) →ₗ[R] (R × R)) := inferInstance
example [IsDomain R] : Module.Free R ((R × R) →ₗ[R] (R × R)) := inferInstance
example [IsDomain R] : Module.Finite R ((R × R) →ₗ[R] (R × R)) := inferInstance
end
end Ksz
end CarlssonFour
