-- corrects: oeis-a289997
import Mathlib

/-!
# OEIS A289997: trajectories of k → (σ(k) + φ(k))/2 that grow for ever

Source: https://oeis.org/A289997, comment of Sep 04 2017: "Conjecturally, all terms of A291790 are
in the sequence, because their trajectories (see example in A291789 for starting value 270) grow
indefinitely." The name of https://oeis.org/A291790 is "Numbers whose trajectory under iteration of
the map k -> (sigma(k)+phi(k))/2 consists only of integers and is unbounded", and its comments say
"AT PRESENT ALL TERMS ARE CONJECTURAL."

**What was wrong.** The statement took the two conjectural properties, an integral and unbounded
trajectory, as hypotheses, and concluded that the trajectory reaches no fixed point. This is
trivial, since a trajectory that reaches a fixed point is bounded.

**What changed.** The properties are now the conclusion, for each of the 49 numbers listed in
A291790.

Notes.
* "Consists only of integers" means that σ(k) + φ(k) is even at every step, so that the division by
  2 is exact.
* A291790 lists 49 terms, from 270 to 828. The theorem is about these numbers, because "the terms of
  A291790" are not known otherwise. They are the numbers up to 828 for which no fraction and no
  prime was met.
* Numerical check: the 49 trajectories merge into 6 (those of 270, 440, 496, 702, 737 and 828). Each
  of the 6 was followed past 10^32, for 138 to 150 steps, without a fraction or a prime.
* A proof for one starting value would already be new. A disproof is a finite computation, if some
  trajectory meets a fraction or a prime.
-/

namespace OMA.S_oeis_a289997_c2

/-- The sum σ(k) + φ(k). -/
def s (k : ℕ) : ℕ := (∑ d ∈ k.divisors, d) + Nat.totient k

/-- The map k → (σ(k) + φ(k))/2. -/
def g (k : ℕ) : ℕ := s k / 2

/-- The terms listed in A291790. -/
def listed : List ℕ :=
  [270, 290, 308, 326, 327, 328, 352, 369, 393, 394, 395, 396, 410, 440, 458, 459, 465, 496, 504,
    510, 525, 559, 560, 570, 606, 616, 620, 685, 686, 702, 712, 725, 734, 735, 737, 738, 745, 746,
    747, 783, 791, 792, 805, 806, 813, 814, 815, 816, 828]

/-- **Conjecture (A289997, A291790).** From each listed number, the trajectory of g consists only of
integers and is unbounded. -/
theorem main : ∀ k ∈ listed, (∀ j : ℕ, Even (s (g^[j] k))) ∧ ∀ B : ℕ, ∃ j : ℕ, B < g^[j] k := by
  sorry

end OMA.S_oeis_a289997_c2
