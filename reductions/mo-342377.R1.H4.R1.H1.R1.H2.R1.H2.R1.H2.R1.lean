import OMAReductions.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at l = 618.
-/

namespace OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ l : ℕ, 309 < l → l ≤ 618 → Odd l →
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

def H2 : Prop :=
  ∀ l : ℕ, 618 < l → Odd l →
    Set.Finite {p : ℕ × ℕ | p.2 ^ 2 = 4 * Nat.ascFactorial p.1 l + 9}

theorem main : H1 → H2 → OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 l hlo
  by_cases h : l ≤ 618
  · exact h1 l hlo h
  · exact h2 l (Nat.lt_of_not_ge h)

end OMA.R_mo_342377_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
