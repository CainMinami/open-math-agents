import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1

/-!
Refine H2 at Q = 600.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H2_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ Q : ℕ, 300 < Q → Q ≤ 600 → ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N →
    ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → ∀ β : ℝ, (q : ℝ) * m * |β| ≤ Q →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ)

def H2 : Prop :=
  ∀ Q : ℕ, 600 < Q → ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, M ≤ m → 0 < m → m*m ≤ N → ∀ b : ℕ, b ≤ N →
    ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → ∀ β : ℝ, (q : ℝ) * m * |β| ≤ Q →
      (∑ x ∈ range N, ‖∑ r ∈ range (2*m),
        (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖^2) ≤
        e * (m : ℝ)^2 * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 Q hlo
  by_cases h : Q ≤ 600
  · exact h1 Q hlo h
  · exact h2 Q (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H2_R1
