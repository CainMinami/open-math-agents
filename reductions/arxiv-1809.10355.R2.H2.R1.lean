import OMAReductions.R_arxiv_1809_10355_R2

-- Reduction arxiv-1809.10355.R2.H2.R1 of step arxiv-1809.10355.R2.H2
-- Credit: @adavidzh


namespace OMA.R_arxiv_1809_10355_R2_H2_R1

open Classical in
open OMA.R_arxiv_1809_10355_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 ≤ n →
    let good := fun C : Finset (Finset (Sym2 (Fin (2 * n)))) =>
      ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
        (∀ i, (T i).IsTree) ∧
        (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
        ∀ b ∈ C, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), 2 * n - 1 < B.card →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ 2 ≤ b.card ∧ b.card ≤ n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → n < b.card + c.card) →
    (∀ b ∈ B, ∀ e ∈ b, good (insert (b.erase e) (B.erase b))) → good B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n →
    let good := fun C : Finset (Finset (Sym2 (Fin (2 * n)))) =>
      ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
        (∀ i, (T i).IsTree) ∧
        (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
        ∀ b ∈ C, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1
    ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), 2 * n - 1 < B.card →
    (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ 2 ≤ b.card ∧ b.card ≤ n) →
    (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → n < b.card + c.card) →
    (∀ b ∈ B, ∀ e ∈ b, good (insert (b.erase e) (B.erase b))) → good B

theorem main : H1 → H2 →
    OMA.R_arxiv_1809_10355_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_1809_10355_R2_H2_R1
