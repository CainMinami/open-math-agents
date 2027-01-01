import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1

-- Reduction Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H2.R1.H2.R1 of step Mathoverflow339137.mathoverflow_339137.R3.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1_H2_R1

open Polynomial Finset
open Mathoverflow339137
open OMA.R_Mathoverflow339137_mathoverflow_339137_R3
open OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (P Q : ℝ[X]), Nonempty (ℝ[X]) → 7 < P.natDegree → 7 < Q.natDegree →
    P.support.card < P.natDegree → Q.support.card < Q.natDegree →
    P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    5 ≤ P.support.card → 5 ≤ Q.support.card → IsZeroOne P

/-- Second half. -/
def H2 : Prop :=
  ∀ (P Q : ℝ[X]), ¬ Nonempty (ℝ[X]) → 7 < P.natDegree → 7 < Q.natDegree →
    P.support.card < P.natDegree → Q.support.card < Q.natDegree →
    P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    5 ≤ P.support.card → 5 ≤ Q.support.card → IsZeroOne P

theorem main : H1 → H2 →
    OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro P Q
  by_cases hc : Nonempty (ℝ[X])
  · exact @h1 P Q hc
  · exact @h2 P Q hc

end OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1_H2_R1_H2_R1
