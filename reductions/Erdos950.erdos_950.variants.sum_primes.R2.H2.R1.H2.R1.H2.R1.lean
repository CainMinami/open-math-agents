import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1_H2_R1

open Filter Finset Erdos950
open scoped Topology Asymptotics Nat.Prime BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → (k : ℝ) * (∑ i ∈ range M, f (Nat.nth Nat.Prime i)) ≤ ((k + 1 : ℕ) : ℝ) * (M : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1_H2_R1_H2_R1
