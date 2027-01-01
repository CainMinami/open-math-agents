import OMAStatements.S_wp_catalan_s_mersenne_conjecture

-- Reduction wp-catalan-s-mersenne-conjecture.R1 of Catalan's Mersenne conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_catalan_s_mersenne_conjecture_R1
open OMA.S_wp_catalan_s_mersenne_conjecture

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ¬ Nat.Prime (catalanMersenne n)

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ¬ Nat.Prime (catalanMersenne n)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_catalan_s_mersenne_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_wp_catalan_s_mersenne_conjecture_R1
