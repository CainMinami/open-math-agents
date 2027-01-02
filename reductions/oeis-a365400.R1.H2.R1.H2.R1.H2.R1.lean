import OMAReductions.R_oeis_a365400_R1_H2_R1_H2_R1
import Mathlib

/-!
Split the short-interval semiprime bound by the length of the interval.

Let x in (p, n] be counted, with r the least prime factor of x and
q = x / r prime, and p + q ≤ x + 1. Then r ≤ q, so r^2 ≤ x ≤ n. From
p - 1 ≤ q (r - 1) and r q ≤ n one gets n ≤ r (n + 1 - p), hence
n ≤ (n + 1 - p)^2. So for every interval with (n + 1 - p)^2 < n nothing is
counted and the bound is the monotonicity of the prime counting function.
This is H1, proved in the same bundle.

H2 keeps the remaining window n ≤ (n + 1 - p)^2 and (n + 1 - p)^3 ≤ p^2,
intervals of length between about the square root of n and p^(2/3). It is
still open: it compares primes with near-balanced semiprimes in such
intervals. A direct check found no failure of the parent for p ≤ 12000.
-/

namespace OMA.R_oeis_a365400_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Intervals shorter than about the square root of n: nothing is counted. -/
def H1 : Prop :=
  ∀ p n : ℕ, 365 < p → p < n → (n + 1 - p)^2 < n →
    Nat.primeCounting p +
      ((Ioc p n).filter fun x =>
        (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1).card ≤ Nat.primeCounting n

/-- The open core: interval lengths between the square root of n and p^(2/3). -/
def H2 : Prop :=
  ∀ p n : ℕ, 365 < p → p < n → n ≤ (n + 1 - p)^2 → (n + 1 - p)^3 ≤ p^2 →
    Nat.primeCounting p +
      ((Ioc p n).filter fun x =>
        (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1).card ≤ Nat.primeCounting n

theorem main : H1 → H2 → OMA.R_oeis_a365400_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p n hp hpn hlen
  by_cases h : (n + 1 - p)^2 < n
  · exact h1 p n hp hpn h
  · exact h2 p n hp hpn (Nat.le_of_not_lt h) hlen

end OMA.R_oeis_a365400_R1_H2_R1_H2_R1_H2_R1
