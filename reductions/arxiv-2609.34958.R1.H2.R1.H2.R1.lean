import OMAReductions.R_arxiv_2609_34958_R1_H2_R1

/-!
Refine H2 at n = 610.
-/

namespace OMA.R_arxiv_2609_34958_R1_H2_R1_H2_R1

open MeasureTheory
open scoped ContDiff ENNReal Pointwise
open OMA.S_arxiv_2609_34958

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 610 → ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : Sphere n → ℝ) (g : Sphere n → Space n),
        SobolevGraph u g →
        MemLp u (ENNReal.ofReal (exponent n)) (surface n) →
        (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) = ((surface n) Set.univ).toReal →
        (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 →
        (∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) < ((surface n) Set.univ).toReal →
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 /
            (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) + δ) *
          (((surface n) Set.univ).toReal - ∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) ≤
          ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)

def H2 : Prop :=
  ∀ n : ℕ, 610 < n → ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : Sphere n → ℝ) (g : Sphere n → Space n),
        SobolevGraph u g →
        MemLp u (ENNReal.ofReal (exponent n)) (surface n) →
        (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) = ((surface n) Set.univ).toReal →
        (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 →
        (∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) < ((surface n) Set.univ).toReal →
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 2 /
            (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) + δ) *
          (((surface n) Set.univ).toReal - ∫ x : Sphere n, (u x) ^ 2 ∂(surface n)) ≤
          ∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)

theorem main : H1 → H2 → OMA.R_arxiv_2609_34958_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 610
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2609_34958_R1_H2_R1_H2_R1
