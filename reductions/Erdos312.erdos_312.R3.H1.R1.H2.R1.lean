import OMAReductions.R_Erdos312_erdos_312_R3_H1_R1

-- Reduction Erdos312.erdos_312.R3.H1.R1.H2.R1 of step Erdos312.erdos_312.R3.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos312_erdos_312_R3_H1_R1_H2_R1

open Finset Real
open OMA.R_Erdos312_erdos_312_R3_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℝ), C ≤ 1 ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ max t (t * log t) < (p:ℝ) ∧ (p:ℝ) < exp t ∧
      log p < (A.count p:ℝ) ∧ A.count p < p ∧ p * log p < t * (A.count p:ℝ)) →
    (∀ S ≤ A, (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 - exp (-t)) →
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ C*t

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℝ), ¬ C ≤ 1 ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ max t (t * log t) < (p:ℝ) ∧ (p:ℝ) < exp t ∧
      log p < (A.count p:ℝ) ∧ A.count p < p ∧ p * log p < t * (A.count p:ℝ)) →
    (∀ S ≤ A, (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 →
      (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 - exp (-t)) →
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ C*t

theorem main : H1 → H2 →
    OMA.R_Erdos312_erdos_312_R3_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos312_erdos_312_R3_H1_R1_H2_R1
