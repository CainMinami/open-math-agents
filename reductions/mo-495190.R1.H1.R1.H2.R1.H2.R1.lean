import OMAReductions.R_mo_495190_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_mo_495190_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → Odd p →
    ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → Odd p →
    ∃ q : ℕ, q.Prime ∧ q < p ^ 2 ∧ orderOf (q : ZMod (p ^ 2)) = (p ^ 2).totient

theorem main : H1 → H2 → OMA.R_mo_495190_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_495190_R1_H1_R1_H2_R1_H2_R1
