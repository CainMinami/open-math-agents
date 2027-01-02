import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H2_R2

-- Reduction Erdos30.erdos_30.R2.H2.R1.H2.R2.H2.R1 of step Erdos30.erdos_30.R2.H2.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∃ K : ℕ, ∀ k M : ℕ, K ≤ k → M ≤ k^2 →
    ∀ A : Finset ℕ, A.card = k → IsSidon (A : Set ℕ) →
    ∀ u ∈ A, ∀ v ∈ A, (∀ x ∈ A, u ≤ x ∧ x ≤ v) → M = v-u+k →
    ∀ n : ℕ, let r := 2^n
    let D := fun d : ℕ => if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(D (j+1)+D (M-(j+1))-1)) 0 / t
    k ≤ r^3 → r^2 ≤ k → (∑ i ∈ range n, Y i) ≤ (k:ℝ)^δ*r

/-
Use a circle of circumference M = diameter + k. For f the indicator of the marks, E(t) is the
sum of squares of the counts in circular windows of width t. The initial width k does not wrap
any positive integer difference into the interior of its triangle.
-/

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∃ K : ℕ, ∀ k M : ℕ, K ≤ k → M ≤ k^2 →
    ∀ A : Finset ℕ, A.card = k → IsSidon (A : Set ℕ) →
    ∀ u ∈ A, ∀ v ∈ A, (∀ x ∈ A, u ≤ x ∧ x ≤ v) → M = v-u+k →
    ∀ n : ℕ, let r := 2^n
    let D := fun d : ℕ => if ∃ x ∈ A, x+d ∈ A then (1:ℝ) else 0
    let Y := fun i : ℕ =>
      let t := k*2^i
      let T := fun d : ℕ => ((2*t-d:ℕ):ℝ) - 2*((t-d:ℕ):ℝ)
      max (∑ j ∈ range (2*t), T (j+1)*(D (j+1)+D (M-(j+1))-1)) 0 / t
    k ≤ r^3 → r^2 ≤ k → (∑ i ∈ range n, Y i) ≤ (k:ℝ)^δ*r

/-
Use a circle of circumference M = diameter + k. For f the indicator of the marks, E(t) is the
sum of squares of the counts in circular windows of width t. The initial width k does not wrap
any positive integer difference into the interior of its triangle.
-/

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H2_R2_H2_R1
