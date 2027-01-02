import OMAReductions.R_oeis_a365339_R2_H1_R1

/-!
Refine H2 at n = 65914.
-/

namespace OMA.R_oeis_a365339_R2_H1_R1_H2_R1

open OMA.S_oeis_a365339

def H1 : Prop :=
  ∀ n : ℕ, 32957 < n → n ≤ 65914 → Even n → g n = Nat.primeCounting n + 64

def H2 : Prop :=
  ∀ n : ℕ, 65914 < n → Even n → g n = Nat.primeCounting n + 64

theorem main : H1 → H2 → OMA.R_oeis_a365339_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 65914
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365339_R2_H1_R1_H2_R1
