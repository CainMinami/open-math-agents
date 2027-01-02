-- corrects: oeis-a143862
import Mathlib

/-!
# A143862: compositions in which every part is divisible by the number of parts, counted

Source: https://oeis.org/A143862
Credit: completing edition by @pankajarm (former edition by @Heart-galaxy and @CubeJerry).

**The entry.** A143862 (offset 0), by Vladeta Jovovic: Number of compositions of n such that
every part is divisible by number of parts. Data 1, 1, 1, 1, 2, 1, 3, 1, 4, 2, 5, 1, 9, ...
Formula section:
  G.f.: Sum_{k>=0} x^(k^2) / (1 - x^k)^k.
  a(n) = Sum_{d|n} binomial(n/d-1, d-1) for n>0 with a(0) = 1. - Paul D. Hanna, Apr 25 2018
  G.f.: 1 + Sum_{n>=1} (x^n/(1-x^n))^n (conjecture). - Joerg Arndt, Jan 04 2024

**What is stated.** A composition of m is a list of positive integers with sum m (the parts, in
order); the empty list is the only composition of 0. a(m) is the number of compositions of m in
which the number of parts (the length of the list) divides every part; the empty composition of
0 has no parts, so it counts, which gives the entry's a(0) = 1. The theorem has three conjuncts,
all about this count: Hanna's divisor-sum formula for every m > 0, a(0) = 1, and Arndt's
generating function, stated as in the former edition (the sum over d >= 1, with a zero summand at
d = 0, in the coefficientwise topology on power series over ℚ).

**Earlier edition.** The former edition (statement by @Heart-galaxy, site PR 21609, with its
companion proof; proof PR 29812 by @CubeJerry; shorter proof in PR 210102 by @oneski) takes
Hanna's divisor sum as the definition of a(m) and proves Arndt's generating function for that
sequence. This edition keeps that conjunct and states it, with Hanna's formula,
for the number of compositions itself.

**Earlier work.** The divisor sum is the classical count: compositions of m with d parts, all
divisible by d, are d times the compositions of m / d with d parts, and there are
binomial(m/d - 1, d - 1) of those. No Lean proof of the count was found (GitHub code search for
A143862 and for this property in Lean, the site's issues and pull requests for A143862, the
public-repository lists); the former edition's Lean proofs are about the divisor sum. New here is
only the Lean proof for the compositions.
-/

namespace OMA.S_oeis_a143862_c2

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

/-- A143862: the number of compositions of `m` (lists of positive integers with sum `m`) in
which the number of parts divides every part. -/
noncomputable def a (m : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = m ∧ ∀ x ∈ l, l.length ∣ x}

/-- The ordinary generating function of the count. -/
noncomputable def generatingFunction : PowerSeries ℚ :=
  PowerSeries.mk fun m => (a m : ℚ)

/-- The summands in Arndt's generating function, indexed by positive d. -/
noncomputable def summand (d : ℕ) : PowerSeries ℚ :=
  if d = 0 then 0 else (X ^ d * (1 - X ^ d)⁻¹) ^ d

/-- Hanna's divisor-sum formula and Arndt's conjectured ordinary generating function, with the sum
over d ≥ 1, for the number of compositions. -/
theorem main :
    (∀ m : ℕ, 0 < m → a m = ∑ d ∈ m.divisors, (m / d - 1).choose (d - 1)) ∧ a 0 = 1 ∧
    generatingFunction = 1 + ∑' d : ℕ, summand d := by
  sorry

end OMA.S_oeis_a143862_c2
