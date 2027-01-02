import OMAReductions.R_oeis_a154727_R3_H1_R1

/-!
Refine H2 at n = 616.
-/

namespace OMA.R_oeis_a154727_R3_H1_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 616 → (n : ℝ) / (2 * Real.log n) <
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        ∑ d ∈ (2 * n - p).divisors,
          (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0

def H2 : Prop :=
  ∀ n : ℕ, 616 < n → (n : ℝ) / (2 * Real.log n) <
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        ∑ d ∈ (2 * n - p).divisors,
          (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0

theorem main : H1 → H2 → OMA.R_oeis_a154727_R3_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 616
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a154727_R3_H1_R1_H2_R1
