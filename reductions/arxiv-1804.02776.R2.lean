import OMAStatements.S_arxiv_1804_02776
import Mathlib

/-!
# Parity-Split Spectral Gap Reduction on Symmetric Groups (arxiv-1804.02776)

Fixes the tuple rank at `k = 4` and separates the spectral-gap comparison between the
regular representation and `4`-tuple actions into even and odd permutation sizes `n`,
unifying the resulting constants via `min c₁ c₂` and `max N₁ N₂`.
-/

namespace OMA.R_arxiv_1804_02776_R2

open OMA.S_arxiv_1804_02776

/-- Spectral-gap comparison at `k = 4` for sufficiently large even `n`. -/
def H1 : Prop :=
  ∃ (c₁ : ℝ) (N₁ : ℕ), 0 < c₁ ∧ c₁ < 1 ∧ 6 ≤ N₁ ∧
    ∀ n : ℕ, N₁ ≤ n → Even n →
      ∀ w : Permutation n → ℝ, (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        c₁ * min (tupleGap 4 w false) (tupleGap 4 w true) ≤ regularGap w

/-- Spectral-gap comparison at `k = 4` for sufficiently large odd `n`. -/
def H2 : Prop :=
  ∃ (c₂ : ℝ) (N₂ : ℕ), 0 < c₂ ∧ c₂ < 1 ∧ 6 ≤ N₂ ∧
    ∀ n : ℕ, N₂ ≤ n → Odd n →
      ∀ w : Permutation n → ℝ, (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        c₂ * min (tupleGap 4 w false) (tupleGap 4 w true) ≤ regularGap w

/-- Nonnegativity of `tupleGap` for symmetric nonnegative weights. -/
def H3 : Prop :=
  ∀ (n : ℕ) (w : Permutation n → ℝ), (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
    0 ≤ min (tupleGap 4 w false) (tupleGap 4 w true)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1804_02776.main := by
  intro h1 h2 h3
  rcases h1 with ⟨c₁, N₁, hc1p, hc1l, hN1, hev⟩
  rcases h2 with ⟨c₂, N₂, hc2p, hc2l, hN2, hodd⟩
  refine ⟨4, min c₁ c₂, max N₁ N₂, le_rfl, lt_min hc1p hc2p, lt_of_le_of_lt (min_le_left _ _) hc1l,
    le_trans hN1 (le_max_left _ _), ?_⟩
  intro n hn w hwnn hwsym
  have hm : 0 ≤ min (tupleGap 4 w false) (tupleGap 4 w true) := h3 n w hwnn hwsym
  rcases Nat.even_or_odd n with he | ho
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
      (hev n (le_trans (le_max_left _ _) hn) he w hwnn hwsym)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm)
      (hodd n (le_trans (le_max_right _ _) hn) ho w hwnn hwsym)

end OMA.R_arxiv_1804_02776_R2
