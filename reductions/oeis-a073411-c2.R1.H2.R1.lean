import OMAReductions.R_oeis_a073411_c2_R1
import Mathlib

/-!
# Reduction oeis-a073411-c2.R1.H2.R1

Split the tail `1000 < k` by the primality of `k + 1`.
`H1`: if `k + 1` is prime, the square `x = (k + 1)^2` is an odd semiprime with
`x - φ(x) - 1 = k`. `H2`: if `k + 1` is composite, it suffices to write `k + 2` as the sum of
two distinct primes `p < q`; both are then odd (since `k + 2 > 4` is even), and `x = p q` gives
`x - φ(x) - 1 = p + q - 2 = k` by `OMA.R_oeis_a073411_c2_R1.key`.
-/

namespace OMA.R_oeis_a073411_c2_R1_H2_R1

open OMA.S_oeis_a073411_c2

/-- The case `k + 1` prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → Even k → (k + 1).Prime →
    ∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k

/-- The case `k + 1` composite: a distinct-prime Goldbach representation of `k + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → Even k → ¬ (k + 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 2

theorem main : H1 → H2 → OMA.R_oeis_a073411_c2_R1.H2 := by
  intro h1 h2 k hk he
  by_cases hk1 : (k + 1).Prime
  · exact h1 k hk he hk1
  · obtain ⟨p, q, hp, hq, hpq, hs⟩ := h2 k hk he hk1
    have hp2 := hp.two_le
    have hq2 : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h | h
      · omega
      · exact h
    have hpo : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · obtain ⟨j, hj⟩ := he
        omega
      · exact h
    obtain ⟨hx, hv⟩ := OMA.R_oeis_a073411_c2_R1.key hp hq hpq hpo hq2
    exact ⟨p * q, hx, by rw [hv]; omega⟩

end OMA.R_oeis_a073411_c2_R1_H2_R1
