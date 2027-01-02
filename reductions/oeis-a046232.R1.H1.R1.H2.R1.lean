import OMAReductions.R_oeis_a046232_R1_H1_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_oeis_a046232_R1_H1_R1_H2_R1

open OMA.S_oeis_a046232
open PowerSeries in

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → k % 4 = 1 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
    ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → k % 4 = 1 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
    ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1

theorem main : H1 → H2 → OMA.R_oeis_a046232_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a046232_R1_H1_R1_H2_R1
