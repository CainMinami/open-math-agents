import OMAReductions.R_arxiv_1809_10355_R2

-- Reduction arxiv-1809.10355.R2.H1.R1 of step arxiv-1809.10355.R2.H1
-- Credit: @adavidzh


namespace OMA.R_arxiv_1809_10355_R2_H1_R1

open Classical in
open OMA.R_arxiv_1809_10355_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 ≤ n →
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), B.card = 2 * n - 1 →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card = n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
      (∀ i, (T i).IsTree) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
      ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n →
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), B.card = 2 * n - 1 →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card = n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
      (∀ i, (T i).IsTree) ∧
      (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
      ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

theorem main : H1 → H2 →
    OMA.R_arxiv_1809_10355_R2.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_1809_10355_R2_H1_R1
