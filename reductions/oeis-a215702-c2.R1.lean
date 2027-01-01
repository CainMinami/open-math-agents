import OMAStatements.S_oeis_a215702_c2

-- Reduction oeis-a215702-c2.R1 of A215702: Number of primes of the form 1 + b^4096 for 1 < b < 10^n.
-- Credit: @adavidzh

namespace OMA.R_oeis_a215702_c2_R1
open OMA.S_oeis_a215702_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ |c - 0.00205697| ≤ 1 / 10 ^ 8 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Li ((10 : ℝ) ^ n))

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ |c - 0.00205697| ≤ 1 / 10 ^ 8 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Li ((10 : ℝ) ^ n))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a215702_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a215702_c2_R1
