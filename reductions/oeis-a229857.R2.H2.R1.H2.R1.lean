import OMAReductions.R_oeis_a229857_R2_H2_R1

/-!
Refine H2 at n = 612.
-/

namespace OMA.R_oeis_a229857_R2_H2_R1_H2_R1

open Finset OMA.S_oeis_a229857

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 612 → ((m n : ℝ)*Real.log 2 - 1.05) * 2^(m n-n-2) ≤
    3*((m n : ℝ)*Real.log 2) *
      ∑ p ∈ (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2))), Real.log p

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → ((m n : ℝ)*Real.log 2 - 1.05) * 2^(m n-n-2) ≤
    3*((m n : ℝ)*Real.log 2) *
      ∑ p ∈ (Icc (2^(n+2)+1) ((2^(2^n)+1)/(3*2^(n+2)+1))).filter
        (fun p : ℕ => p.Prime ∧ 2^(n+2) ∣ p-1 ∧ Odd ((p-1)/2^(n+2))), Real.log p

theorem main : H1 → H2 → OMA.R_oeis_a229857_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a229857_R2_H2_R1_H2_R1
