import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H1_R1

-- Reduction Erdos312.erdos_312.R1.H1.R1.H1.R1.H2.R1 of step Erdos312.erdos_312.R1.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos312_erdos_312_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (L : ℝ), L ≤ 1 ∧ 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, p.Prime) →
    (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
    (∀ p ∈ A, 2 ≤ A.count p ∧ (A.count p)^2 ≤ p ∧ L * Real.log p < (A.count p : ℝ)) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Second half. -/
def H2 : Prop :=
  ∃ (L : ℝ), ¬ L ≤ 1 ∧ 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, p.Prime) →
    (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
    (∀ p ∈ A, 2 ≤ A.count p ∧ (A.count p)^2 ≤ p ∧ L * Real.log p < (A.count p : ℝ)) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

theorem main : H1 → H2 →
    OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨L, _hc, hrest⟩
  exact ⟨L, hrest⟩

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1_H2_R1
