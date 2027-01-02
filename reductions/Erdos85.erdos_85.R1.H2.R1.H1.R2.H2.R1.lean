import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1_H1_R2

-- Reduction Erdos85.erdos_85.R1.H2.R1.H1.R2.H2.R1 of step Erdos85.erdos_85.R1.H2.R1.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2_H2_R1

open SimpleGraph
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ ∀ n ≥ N, Odd n → ∀ d M : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) →
    d < Erdos85.f n

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ ∀ n ≥ N, Odd n → ∀ d M : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) →
    d < Erdos85.f n

theorem main : H1 → H2 →
    OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2_H2_R1
