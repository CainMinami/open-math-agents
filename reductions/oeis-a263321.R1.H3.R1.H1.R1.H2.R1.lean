import OMAReductions.R_oeis_a263321_R1_H3_R1_H1_R1

/-!
Refine H2 at n = 620.
-/

namespace OMA.R_oeis_a263321_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a263321

def H1 : Prop :=
  ∀ n : ℕ, 310 < n → n ≤ 620 → 4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    a n % 8 = 4 →
    False

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 4 * ((Finset.Icc 1 n).filter
      (fun k => Even ((Nat.totient k * Nat.primeCounting (k ^ 2)) / 2))).card ≤ a n →
    a n % 8 = 4 →
    False

theorem main : H1 → H2 → OMA.R_oeis_a263321_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 620
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263321_R1_H3_R1_H1_R1_H2_R1
