import OMAStatements.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088

-- Reduction do-balance-gap-records-for-four-p-th-powers-always-increase-p-0088.R3 of Do balance-gap records for four p-th powers always increase by one for p ≥ 4?
-- Credit: @adavidzh

namespace OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3
open OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → 4 ≤ p → ∀ r s : ℕ, r < s → IsRecord p r → IsRecord p s →
    (∀ t, r < t → t < s → ¬ IsRecord p t) → gap p s = gap p r + 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → 4 ≤ p → ∀ r s : ℕ, r < s → IsRecord p r → IsRecord p s →
    (∀ t, r < t → t < s → ¬ IsRecord p t) → gap p s = gap p r + 1

theorem main : H1 → H2 →
    type_of% @OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R3
