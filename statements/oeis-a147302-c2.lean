-- corrects: oeis-a147302
import Mathlib

/-!
# A147302 : records of the quality in the abc conjecture, and their finiteness under that conjecture

Source: https://oeis.org/A147302
Credit: @pankajarm

## The entry
Name: 'Numbers k where records occur in the expression log(k) / log(A147298(k)).'
Comments (Artur Jasinski, Nov 05 2008): 'This sequence is list of successive records in the abc
conjecture.' and 'No more terms up to 10^20.' Data: 2, 9, 81, 128, 2401, 4375, 6436343.
A147298: 'Minimum of rad(m (n - m) n) for 0 < m < n, gcd(m,n) = 1, where rad(k) = A007947(k) =
product of prime factors of k' (offset 2).

## What is stated
This is BACKGROUND on a sequence whose entry contains no conjecture of its own; clause 3 is
CONDITIONAL on the abc conjecture, which is open. `R c` is A147298, `quality c` is
`log c / log (R c)`, and `records` is the set of all `c ≥ 2` whose quality is larger than that of every
`t` with `2 ≤ t < c`; so `records` is the set of terms of the sequence. `main` says
1. the records up to 81 are exactly 2, 9 and 81, the first three terms of the entry;
2. without any hypothesis, infinitely many `c` have quality greater than 1;
3. if the abc conjecture holds, then there are only finitely many records, that is, the sequence is
   finite. The form of the conjecture used (`ABC`) is that for every `ε > 0` only finitely many `c`
   are sums `a + b` of coprime positive integers with `rad (a b c) ^ (1 + ε) < c`.

Not covered: whether the sequence is finite without the abc conjecture, whether 6436343 is its last
term, the terms after 81, and the search up to 10^20 that the entry reports.

## How it is settled
1. A finite check: for `c < 81` with `c ≠ 9` one has `c ^ 5 ≤ R c ^ 6`, so the quality is at most 6/5,
while `R 9 = 6` makes the quality of 9 larger than 6/5, and `R 81 ≤ 30 < 36` makes that of 81 larger again.
2. Take `c = 9 ^ n = 1 + 8 k`: the radical is at most `2 k * 3 < c`.
3. A record after 9 has quality above 6/5, so it is one of the finitely many `c` in the abc conjecture with
`ε = 1/5`. These arguments are elementary and standard.

## Earlier work
The parent states an equivalence between two ways of writing the record condition, which unfolds the
definition and says nothing about the sequence (review issue 174748 by Tachy, confirmed by CydeWeys and
jswiergo).
-/

namespace OMA.S_oeis_a147302_c2

open UniqueFactorizationMonoid

/-- All values `rad (m (c - m) c)` with `0 < m < c` and `m` coprime to `c`. -/
def radicals (c : ℕ) : Set ℕ :=
  {r : ℕ | ∃ m : ℕ, 0 < m ∧ m < c ∧ Nat.Coprime m c ∧ r = radical (m * (c - m) * c)}

/-- A147298: the least of these radicals, for `c ≥ 2`. -/
noncomputable def R (c : ℕ) : ℕ := sInf (radicals c)

/-- The expression `log c / log (R c)` whose records are listed. -/
noncomputable def quality (c : ℕ) : ℝ := Real.log c / Real.log (R c)

/-- The set of terms of A147302. -/
def records : Set ℕ := {c : ℕ | 2 ≤ c ∧ ∀ t : ℕ, 2 ≤ t → t < c → quality t < quality c}

/-- The abc conjecture of Masser and Oesterlé. -/
def ABC : Prop := ∀ ε : ℝ, 0 < ε →
  {c : ℕ | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
    ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) < c}.Finite

/-- The records up to 81, infinitely many qualities above 1, and finiteness of the sequence under the
abc conjecture. -/
theorem main :
    records ∩ Set.Iic 81 = {2, 9, 81} ∧
    {c : ℕ | 2 ≤ c ∧ 1 < quality c}.Infinite ∧
    (ABC → records.Finite) := by
  sorry

end OMA.S_oeis_a147302_c2
