import OMAStatements.S_arxiv_2407_04570_c2

-- Reduction arxiv-2407.04570-c2.R1 of A degree bound for planar functions
-- Credit: @adavidzh

namespace OMA.R_arxiv_2407_04570_c2_R1
open OMA.S_arxiv_2407_04570_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (p n d : ℕ), p % 2 = 0 → p.Prime → 0 < n → 0 < d → d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

/-- Second half. -/
def H2 : Prop :=
  ∀ (p n d : ℕ), p % 2 ≠ 0 → p.Prime → 0 < n → 0 < d → d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2407_04570_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p n d
  by_cases hc : p % 2 = 0
  · exact @h1 p n d hc
  · exact @h2 p n d hc

end OMA.R_arxiv_2407_04570_c2_R1
