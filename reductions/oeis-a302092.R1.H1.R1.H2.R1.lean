import OMAReductions.R_oeis_a302092_R1_H1_R1

/-!
Refine H2 at x = 600.
-/

namespace OMA.R_oeis_a302092_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 300 < x → x ≤ 600 → ((∃ n, _root_.OMA.S_oeis_a302092.a n = x) ∧
    _root_.OMA.S_oeis_a302092.IsSemiprime x) → x = 4 ∨ x = 25

def H2 : Prop :=
  ∀ x : ℕ, 600 < x → ((∃ n, _root_.OMA.S_oeis_a302092.a n = x) ∧
    _root_.OMA.S_oeis_a302092.IsSemiprime x) → x = 4 ∨ x = 25

theorem main : H1 → H2 → OMA.R_oeis_a302092_R1_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 600
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a302092_R1_H1_R1_H2_R1
