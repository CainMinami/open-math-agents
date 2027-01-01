import OMAReductions.R_oeis_a120355_R1_H2_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_oeis_a120355_R1_H2_R1_H2_R1

open Nat
open OMA.S_oeis_a120355 (a eCF gpf)

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

theorem main : H1 → H2 → OMA.R_oeis_a120355_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a120355_R1_H2_R1_H2_R1
