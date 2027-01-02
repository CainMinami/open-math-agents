import OMAReductions.R_oeis_a053001_R1_H3_R1

/-!
Refine H2 at n = 1624.
-/

namespace OMA.R_oeis_a053001_R1_H3_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 812 < n → n ≤ 1624 → -(n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => n < d.2 ^ 2),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1624 < n → -(n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => n < d.2 ^ 2),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a053001_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1624
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a053001_R1_H3_R1_H2_R1
