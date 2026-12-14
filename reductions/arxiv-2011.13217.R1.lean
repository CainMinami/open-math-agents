import OMAStatements.S_arxiv_2011_13217

/-!
# Unbiased vs. Strictly Biased Regime Reduction for `arxiv-2011.13217`

Splits Larcher's sharp Maker–Breaker threshold conjecture on random `s`-uniform hypergraphs
(`0 < m ≤ b`, `m + 2 ≤ s`) into:
- `H1`: unbiased games (`b = m`), where Maker and Breaker claim equally many vertices per round,
- `H2`: strictly biased games (`m < b`), where Breaker has a strictly larger per-round quota.
-/

open Filter OMA.S_arxiv_2011_13217
open scoped Topology

namespace OMA.R_arxiv_2011_13217_R1

/-- Unbiased regime (`b = m`): sharp Maker–Breaker threshold at `C / n^(s - 1)`. -/
def H1 : Prop :=
  ∀ m s : ℕ, 0 < m → m + 2 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
        ((∀ᶠ n : ℕ in atTop, p n ≤ (C - ε) / (n : ℝ) ^ (s - 1)) →
          Tendsto (fun n => winProbability n s m m (p n)) atTop (𝓝 0)) ∧
        ((∀ᶠ n : ℕ in atTop, (C + ε) / (n : ℝ) ^ (s - 1) ≤ p n) →
          Tendsto (fun n => winProbability n s m m (p n)) atTop (𝓝 1))

/-- Strictly biased regime (`m < b`): sharp Maker–Breaker threshold at `C / n^(s - 1)`. -/
def H2 : Prop :=
  ∀ m b s : ℕ, 0 < m → m < b → m + 2 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
        ((∀ᶠ n : ℕ in atTop, p n ≤ (C - ε) / (n : ℝ) ^ (s - 1)) →
          Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 0)) ∧
        ((∀ᶠ n : ℕ in atTop, (C + ε) / (n : ℝ) ^ (s - 1) ≤ p n) →
          Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 1))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2011_13217.main := by
  intro h1 h2 m b s hm hmb hs
  rcases eq_or_lt_of_le hmb with rfl | hlt
  · exact h1 m s hm hs
  · exact h2 m b s hm hlt hs

end OMA.R_arxiv_2011_13217_R1
