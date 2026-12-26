module

public import CarlssonFour.KoszulBase

@[expose] public section

/-! The core of Section 6: the resolution embeds modulo the maximal ideal. -/

namespace CarlssonFour
namespace Ksz

universe u
variable {R : Type u} [CommRing R] (f : Fin 4 → R) {V P : Type u} [AddCommGroup V] [Module R V]
  [AddCommGroup P] [Module R P] {I : Ideal R}

lemma cone_apply' {F L : Type u} [AddCommGroup F] [Module R F] [AddCommGroup L] [Module R L]
    (D : F →ₗ[R] F) (φ : L →ₗ[R] F) (y : F × L) :
    cone D φ y = (D y.1 + φ y.2, 0) := cone_apply D φ y.1 y.2

lemma sub_cancel_r {G : Submodule R V} {x y : V} (h : y ∈ G) : x - y ∈ G ↔ x ∈ G :=
  ⟨fun k => by simpa using add_mem k h, fun k => sub_mem k h⟩

/-- the exactness statements -/
def Ex (f : Fin 4 → R) (V : Type u) [AddCommGroup V] [Module R V] : Prop :=
  LinearMap.ker (d4 f V) = ⊥ ∧ LinearMap.ker (d3 f V) = LinearMap.range (d4 f V) ∧
    LinearMap.ker (d2 f V) = LinearMap.range (d3 f V) ∧
    LinearMap.ker (d1 f V) = LinearMap.range (d2 f V)

lemma iff_of_ker {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] {g : X →ₗ[R] Y} {g' : Y →ₗ[R] Z}
    (h : LinearMap.ker g' = LinearMap.range g) (l : Y) : g' l = 0 ↔ ∃ l', l = g l' := by
  rw [← LinearMap.mem_ker, h, LinearMap.mem_range]
  exact exists_congr fun _ => eq_comm

/-- a surjection modulo `I` of a finite module is injective modulo `I` -/
lemma inj_of_surj [Module.Finite R V] (g : V →ₗ[R] V) (h : ∀ v, ∃ l, v - g l ∈ N I V) (l : V)
    (hl : g l ∈ N I V) : l ∈ N I V := by
  let g' : (V ⧸ N I V) →ₗ[R] (V ⧸ N I V) := (N I V).mapQ (N I V) g fun x hx => N_map g hx
  have hs : Function.Surjective g' := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨l, hl⟩ := h v
    exact ⟨Submodule.Quotient.mk l, ((Submodule.Quotient.eq _).2 hl).symm⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism g' hs
  rw [← Submodule.Quotient.mk_eq_zero]
  apply hi
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 hl

theorem core [Module.Free R V] [Module.Finite R V] [Module.Free R P]
    (hf : ∀ i, f i ∈ I) (EV : Ex f V) (EW : Ex f (V →ₗ[R] V))
    (hac : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Free R M] (D : M →ₗ[R] M),
      (∀ x, D (D x) = 0) → (∀ x, D x = 0 → ∃ z, x = D z) → ∀ x, D x ∈ N I M →
      ∃ z, x - D z ∈ N I M)
    (D : P →ₗ[R] P) (u : V →ₗ[R] P) (h0 : St D u) (hD : ∀ x, D x ∈ N I P)
    (hu : ∀ v, u v ∈ N I P → v ∈ N I V) (lam : P →ₗ[R] V) (lD : ∀ x, lam (D x) = 0)
    (lu : ∀ v, lam (u v) = 0) (ls : ∀ v, ∃ y, lam y = v)
    (hδ : ∀ l, (∃ y, u l = D y) ↔ ∃ l', l = d1 f V l') :
    ∃ ψ : ((V × (Fin 4 → V)) × (Fin 6 → V)) × (Fin 4 → V) →ₗ[R] P,
      ∀ l, ψ l ∈ N I P → l ∈ N I _ := by
  obtain ⟨E4, E3, E2, E1⟩ := EV
  obtain ⟨-, W3, W2, -⟩ := EW
  obtain ⟨p, h1, S1, e1⟩ := h0.step (d1 f V) hδ
  obtain ⟨x2, h2, S2, e2⟩ := S1.step (d2 f V) (fun l => (e1 l).trans (iff_of_ker E1 l))
  obtain ⟨x3, h3, S3, e3⟩ := S2.step (d3 f V) (fun l => (e2 l).trans (iff_of_ker E2 l))
  obtain ⟨x4, h4, S4, e4⟩ := S3.step (d4 f V) (fun l => (e3 l).trans (iff_of_ker E3 l))
  obtain ⟨x5, -, S5, -⟩ := S4.step (0 : PUnit.{u+1} →ₗ[R] V) (fun l => (e4 l).trans (by
    rw [← LinearMap.mem_ker, E4, Submodule.mem_bot]; simp))
  have ac := hac _ _ S5.sq (fun x hx => by
    obtain ⟨y, l, h⟩ := S5.gen x hx
    exact ⟨y, by rw [h, Subsingleton.elim l 0, map_zero, add_zero]⟩)
  clear e1 e2 e3 e4 S1 S2 S3 S4 S5 x5
  simp only [cone_apply', LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero, zero_add, d1_d2, d2_d3, d3_d4, and_true, add_zero] at h2 h3 h4
  let q := LinearMap.fst R _ _ ∘ₗ x2
  let h := LinearMap.snd R _ _ ∘ₗ x2
  let r := LinearMap.fst R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ x3
  let k := LinearMap.snd R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ x3
  let g := LinearMap.snd R _ _ ∘ₗ x3
  let s := LinearMap.fst R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ x4
  let o := LinearMap.snd R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ x4
  let n := LinearMap.snd R _ _ ∘ₗ LinearMap.fst R _ _ ∘ₗ x4
  let m := LinearMap.snd R _ _ ∘ₗ x4
  have r2 (l) : D (q l) + u (h l) + p (d2 f V l) = 0 := h2 l
  have r3 (l) : D (r l) + u (k l) + p (g l) + q (d3 f V l) = 0 := (h3 l).1
  have r3' (l) : d1 f V (g l) + h (d3 f V l) = 0 := (h3 l).2
  have r4 (l) : D (s l) + u (o l) + p (n l) + q (m l) + r (d4 f V l) = 0 := (h4 l).1.1
  have r4' (l) : d1 f V (n l) + h (m l) + k (d4 f V l) = 0 := (h4 l).1.2
  have r4'' (l) : d2 f V (m l) + g (d4 f V l) = 0 := (h4 l).2
  clear h2 h3 h4
  -- the off-diagonal blocks vanish modulo `I`
  have hh (l) : h l ∈ N I V := by
    apply hu
    have : u (h l) = -(D (q l) + p (d2 f V l)) := by
      linear_combination (norm := module) (1 : R) • r2 l
    rw [this]
    exact neg_mem (add_mem (hD _) (N_map _ (N_d2 f hf _)))
  have hg (l) : g l ∈ N I (Fin 4 → V) := by
    refine N_of_cmp g (fun c v => N_pi.2 ?_) l
    have e := r3' (Pi.single c v)
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk] at e
    have nh (b w) : h (Pi.single b w) ∈ N I V := hh _
    fin_cases c
    · simp only [Fin.zero_eta, d3_s0, sm, map_add, map_sub, map_smul] at e ⊢
      have t := star f hf E1 ![g (Pi.single 0 v) 0 + h (Pi.single 3 v),
        g (Pi.single 0 v) 1 - h (Pi.single 1 v), g (Pi.single 0 v) 2 + h (Pi.single 0 v),
        g (Pi.single 0 v) 3] (by simp; linear_combination (norm := module) (1 : R) • e)
      intro i; fin_cases i
      · exact (add_mem_cancel_right (nh _ _)).1 (t 0)
      · exact (sub_cancel_r (nh _ _)).1 (t 1)
      · exact (add_mem_cancel_right (nh _ _)).1 (t 2)
      · exact t 3
    · simp only [Fin.mk_one, d3_s1, sm, map_add, map_sub, map_smul] at e ⊢
      have t := star f hf E1 ![g (Pi.single 1 v) 0 + h (Pi.single 4 v),
        g (Pi.single 1 v) 1 - h (Pi.single 2 v), g (Pi.single 1 v) 2,
        g (Pi.single 1 v) 3 + h (Pi.single 0 v)]
        (by simp; linear_combination (norm := module) (1 : R) • e)
      intro i; fin_cases i
      · exact (add_mem_cancel_right (nh _ _)).1 (t 0)
      · exact (sub_cancel_r (nh _ _)).1 (t 1)
      · exact t 2
      · exact (add_mem_cancel_right (nh _ _)).1 (t 3)
    · simp only [Fin.reduceFinMk, d3_s2, sm, map_add, map_sub, map_smul] at e ⊢
      have t := star f hf E1 ![g (Pi.single 2 v) 0 + h (Pi.single 5 v),
        g (Pi.single 2 v) 1, g (Pi.single 2 v) 2 - h (Pi.single 2 v),
        g (Pi.single 2 v) 3 + h (Pi.single 1 v)]
        (by simp; linear_combination (norm := module) (1 : R) • e)
      intro i; fin_cases i
      · exact (add_mem_cancel_right (nh _ _)).1 (t 0)
      · exact t 1
      · exact (sub_cancel_r (nh _ _)).1 (t 2)
      · exact (add_mem_cancel_right (nh _ _)).1 (t 3)
    · simp only [Fin.reduceFinMk, d3_s3, sm, map_add, map_sub, map_smul] at e ⊢
      have t := star f hf E1 ![g (Pi.single 3 v) 0,
        g (Pi.single 3 v) 1 + h (Pi.single 5 v), g (Pi.single 3 v) 2 - h (Pi.single 4 v),
        g (Pi.single 3 v) 3 + h (Pi.single 3 v)]
        (by simp; linear_combination (norm := module) (1 : R) • e)
      intro i; fin_cases i
      · exact t 0
      · exact (add_mem_cancel_right (nh _ _)).1 (t 1)
      · exact (sub_cancel_r (nh _ _)).1 (t 2)
      · exact (add_mem_cancel_right (nh _ _)).1 (t 3)
  have hk (l) : k l ∈ N I V := by
    apply hu
    have : u (k l) = -(D (r l) + p (g l) + q (d3 f V l)) := by
      linear_combination (norm := module) (1 : R) • r3 l
    rw [this]
    exact neg_mem (add_mem (add_mem (hD _) (N_map _ (hg _))) (N_map _ (N_d3 f hf _)))
  -- the last coordinate
  have l2 (l) := congrArg lam (r2 l)
  have l3 (l) := congrArg lam (r3 l)
  have l4 (l) := congrArg lam (r4 l)
  simp only [map_add, lD, lu, zero_add, map_zero] at l2 l3 l4
  obtain ⟨c, hc⟩ := dual1 f W3 (lam ∘ₗ p) l2
  simp only [LinearMap.comp_apply] at hc
  obtain ⟨b, hb⟩ := dual2 f W2 (lam ∘ₗ q - c ∘ₗ h) (fun w => by
    have e1 := l3 w
    have e2 := congrArg c (r3' w)
    rw [hc] at e1
    simp only [map_add, map_zero, LinearMap.sub_apply, LinearMap.comp_apply] at e2 ⊢
    linear_combination (norm := module) (1 : R) • e1 - (1 : R) • e2)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_iff_eq_add] at hb
  have hr := dual3 f hf E1 (lam ∘ₗ r - b ∘ₗ g - c ∘ₗ k) (fun w => by
    have e1 := l4 w
    have e2 := congrArg c (r4' w)
    have e3 := congrArg b (r4'' w)
    rw [hc, hb] at e1
    simp only [map_add, map_zero, LinearMap.sub_apply, LinearMap.comp_apply] at e2 e3 ⊢
    linear_combination (norm := module) (1 : R) • e1 - (1 : R) • e2 - (1 : R) • e3)
  have np (l) : lam (p l) ∈ N I V := by rw [hc]; exact N_map _ (N_d1 f hf _)
  have nq (l) : lam (q l) ∈ N I V := by
    rw [hb]; exact add_mem (N_map _ (N_d2 f hf _)) (N_map _ (hh _))
  have nr (l) : lam (r l) ∈ N I V := by
    have := add_mem (add_mem (hr l) (N_map b (hg l))) (N_map c (hk l))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    convert this using 1
    abel
  -- acyclicity modulo `I`, written out
  have AC (y : P) (l0 : V) (t1 : Fin 4 → V) (t2 : Fin 6 → V) (t3 : Fin 4 → V)
      (a0 : D y + u l0 + p t1 + q t2 + r t3 ∈ N I P)
      (a1 : d1 f V t1 + h t2 + k t3 ∈ N I V) (a2 : d2 f V t2 + g t3 ∈ N I (Fin 4 → V)) :
      ∃ y' l0' t1' t2' t3' t4', y - (D y' + u l0' + p t1' + q t2' + r t3' + s t4') ∈ N I P ∧
        l0 - (d1 f V t1' + h t2' + k t3' + o t4') ∈ N I V ∧
        t1 - (d2 f V t2' + g t3' + n t4') ∈ N I (Fin 4 → V) ∧
        t2 - (d3 f V t3' + m t4') ∈ N I (Fin 6 → V) ∧
        t3 - d4 f V t4' ∈ N I (Fin 4 → V) := by
    obtain ⟨⟨⟨⟨⟨⟨y', l0'⟩, t1'⟩, t2'⟩, t3'⟩, t4'⟩, hz⟩ := ac (((((y, l0), t1), t2), t3), 0) (by
      simp only [cone_apply', LinearMap.prod_apply, Function.prod_apply, map_zero, N_prod, Prod.fst_add,
        Prod.snd_add, zero_add, add_zero]
      exact ⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, N_d3 f hf _⟩, zero_mem _⟩, zero_mem _⟩)
    simp only [cone_apply', LinearMap.prod_apply, Function.prod_apply, N_prod, Prod.fst_add, Prod.fst_sub,
        Prod.snd_sub, Prod.snd_add, zero_add] at hz
    exact ⟨y', l0', t1', t2', t3', t4', hz.1.1.1.1.1, hz.1.1.1.1.2, hz.1.1.1.2, hz.1.1.2, hz.1.2⟩
  have hs (l) (hl : lam (s l) ∈ N I V) : l ∈ N I V := by
    refine inj_of_surj (lam ∘ₗ s) (fun v => ?_) l hl
    obtain ⟨y, rfl⟩ := ls v
    obtain ⟨y', l0', t1', t2', t3', t4', a, -⟩ := AC y 0 0 0 0 (by simpa using hD y) (by simp)
      (by simp)
    refine ⟨t4', ?_⟩
    have a' := add_mem (add_mem (add_mem (N_map lam a) (np t1')) (nq t2')) (nr t3')
    simp only [map_sub, map_add, lD, lu] at a'
    convert a' using 1
    simp only [LinearMap.comp_apply]
    abel
  refine ⟨((u.coprod p).coprod q).coprod r, ?_⟩
  rintro ⟨⟨⟨l0, t1⟩, t2⟩, t3⟩ hl
  simp only [LinearMap.coprod_apply] at hl
  obtain ⟨y', l0', t1', t2', t3', t4', a, b0, b1, b2, b3⟩ := AC 0 l0 t1 t2 t3 (by simpa using hl)
    (add_mem (add_mem (N_d1 f hf _) (hh _)) (hk _)) (add_mem (N_d2 f hf _) (hg _))
  have ht : t4' ∈ N I V := by
    apply hs
    have a' := neg_mem (add_mem (add_mem (add_mem (N_map lam a) (np t1')) (nq t2')) (nr t3'))
    simp only [map_sub, map_add, lD, lu, map_zero] at a'
    convert a' using 1
    abel
  simp only [N_prod]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (sub_cancel_r (add_mem (add_mem (add_mem (N_d1 f hf _) (hh _)) (hk _))
      (N_map _ ht))).1 b0
  · exact (sub_cancel_r (add_mem (add_mem (N_d2 f hf _) (hg _)) (N_map _ ht))).1 b1
  · exact (sub_cancel_r (add_mem (N_d3 f hf _) (N_map _ ht))).1 b2
  · exact (sub_cancel_r (N_d4 f hf _)).1 b3

end Ksz
end CarlssonFour
