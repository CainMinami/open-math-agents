import OMAStatements.S_wp_do_any_odd_noncototients_exist

-- Reduction wp-do-any-odd-noncototients-exist.R1 of Do any odd noncototients exist?
-- Credit: @adavidzh

namespace OMA.R_wp_do_any_odd_noncototients_exist_R1
open OMA.S_wp_do_any_odd_noncototients_exist

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ Odd n ∧ ¬ IsCototient n

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ Odd n ∧ ¬ IsCototient n

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_do_any_odd_noncototients_exist.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_wp_do_any_odd_noncototients_exist_R1
