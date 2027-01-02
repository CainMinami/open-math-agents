import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at d = 602.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ d : ℕ, 301 < d → d ≤ 602 → ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ H ≥ B, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (m : ℤ) * |∑ r ∈ Ioc H (2 * H), ∑ x ∈ Icc 1 (r * N),
      ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))| ≤
      (H : ℤ) ^ 2 * N

def H2 : Prop :=
  ∀ d : ℕ, 602 < d → ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ H ≥ B, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (m : ℤ) * |∑ r ∈ Ioc H (2 * H), ∑ x ∈ Icc 1 (r * N),
      ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))| ≤
      (H : ℤ) ^ 2 * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 602
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
