import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (100600, 201200] at n = 150900.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 100600 < n → n ≤ 150900 → Even n →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 150900 < n → n ≤ 201200 → Even n →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150900
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
