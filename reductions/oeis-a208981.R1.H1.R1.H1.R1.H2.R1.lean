import OMAReductions.R_oeis_a208981_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a208981

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 16 = 7 → ∃ B : ℕ, Set.Infinite {k : ℕ | collatz^[k] n ≤ B}

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 16 = 7 → ∃ B : ℕ, Set.Infinite {k : ℕ | collatz^[k] n ≤ B}

theorem main : H1 → H2 → OMA.R_oeis_a208981_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1
