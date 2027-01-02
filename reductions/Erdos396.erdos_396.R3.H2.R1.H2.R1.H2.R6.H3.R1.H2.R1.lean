import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1

/-!
Refine H2 at K = 600.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 600 → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ K : ℕ, 600 < K → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 600
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1_H2_R1
