module

public import CarlssonFour.PeriodAux6

@[expose] public section

/-! Section 2. -/

open Matrix

namespace CarlssonFour

universe u

/-- Section 2 -/
theorem exists_perSys {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hp : 3 ≤ p)
  (X : FinData k p) (h0 : X.h ≠ 0) (h16 : X.h < 16) :
  ∃ n, 1 ≤ n ∧ n ≤ 7 ∧ X.h = 2 * n ∧ Nonempty (PerSys k p n) := by
  have hprime : p.Prime := Fact.out
  obtain ⟨C⟩ := Per.exists_con X
  have hpos : 0 < X.h := Nat.pos_of_ne_zero h0
  obtain ⟨n, hn, hb⟩ := C.balanced hp h16
  refine ⟨n, by omega, by omega, hn, ?_⟩
  by_cases he : Even (C.q' ⟨0, hpos⟩)
  · clear h0 h16
    generalize X.h = m at C hn hb hpos he
    subst hn
    exact Per.main hprime hp C (fun i hi => by
      rwa [show i = ⟨0, hpos⟩ from Fin.ext hi]) hb
  · obtain ⟨n', hn', hb'⟩ := (C.shift 1).balanced hp h16
    obtain rfl : n' = n := by omega
    have he' : Even ((C.shift 1).q' ⟨0, hpos⟩) := by
      change Even (C.q' ⟨0, hpos⟩ + 1)
      rw [Int.even_add_one]; exact he
    generalize C.shift 1 = C' at hb' he'
    clear hb he C h0 h16
    generalize X.h = m at C' hn hb' hpos he'
    subst hn
    exact Per.main hprime hp C' (fun i hi => by
      rwa [show i = ⟨0, hpos⟩ from Fin.ext hi]) hb'

end CarlssonFour
