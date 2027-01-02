import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1

/-!
Refine H2 at n = 102000.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 51000 < n → n ≤ 102000 → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 102000 < n → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 102000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H1_R1_H2_R1
