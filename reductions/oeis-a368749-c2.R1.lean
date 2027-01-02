import OMAStatements.S_oeis_a368749_c2

-- Reduction oeis-a368749-c2.R1 of A368749: a(n) is the smallest prime p such that there are n numbers between p and nextprime(p) which are not prime powers.
-- Credit: @adavidzh

namespace OMA.R_oeis_a368749_c2_R1
open OMA.S_oeis_a368749_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧
      ((Finset.Ioo p q).filter (fun m : ℕ => ¬ IsPrimePow m)).card = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a368749_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a368749_c2_R1
