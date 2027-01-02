import OMAReductions.R_Erdos734_erdos_734_R2_H2_R1_H1_R1

-- Reduction Erdos734.erdos_734.R2.H2.R1.H1.R1.H2.R1 of step Erdos734.erdos_734.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos734_erdos_734_R2_H2_R1_H1_R1_H2_R1

open Filter Finset

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ (P : Finset (Finset (Fin n))) (d : ℕ),
      (∀ e ∈ P, 3 ≤ e.card ∧ e.card < n) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) ∧
      (∀ t : ℕ, {e ∈ P | e.card = t}.card ≤ d) ∧
      d ^ 2 ≤ C * n ∧ n.choose 2 ≤ (∑ e ∈ P, e.card.choose 2) + d

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ (P : Finset (Finset (Fin n))) (d : ℕ),
      (∀ e ∈ P, 3 ≤ e.card ∧ e.card < n) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) ∧
      (∀ t : ℕ, {e ∈ P | e.card = t}.card ≤ d) ∧
      d ^ 2 ≤ C * n ∧ n.choose 2 ≤ (∑ e ∈ P, e.card.choose 2) + d

theorem main : H1 → H2 →
    OMA.R_Erdos734_erdos_734_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos734_erdos_734_R2_H2_R1_H1_R1_H2_R1
