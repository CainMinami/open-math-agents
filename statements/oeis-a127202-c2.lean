-- corrects: oeis-a127202
import Mathlib

/-!
# A127202 : a gcd-controlled greedy sequence is a permutation of the positive integers

Source: https://oeis.org/A127202
Credit: @pankajarm

## The entry
Name: `a(1)=1, a(2)=2; a(n) = the smallest positive integer not occurring earlier in the sequence such that gcd(a(n), a(n-1))
does not equal gcd(a(n-1), a(n-2)).` Offset 1, data 1, 2, 4, 3, 6, 5, 10, 7, 14, 8, ...
Comment (Leroy Quet, Jan 08 2007): `This sequence appears to be a permutation of the positive integers.`
Comment (N. J. A. Sloane, Jan 26 2017): `Theorem: This is a permutation of the positive integers.` (with an outline in
seven steps and a link to the details).

## What is stated
This is BACKGROUND: the theorem recorded in the entry, which answers Quet's question of 2007, proved from the definition in the name.
The theorem says:
* the first seven terms are 1, 2, 4, 3, 6, 5, 10, as in the entry;
* for every `n >= 3`, `a n` is the least element of the set of positive integers `m` that differ from `a 1, ..., a (n-1)` and
  satisfy `gcd(m, a(n-1)) != gcd(a(n-1), a(n-2))`. In particular this set is never empty, so the sequence is infinite;
* `a` maps the indices `n >= 1` one-to-one onto the positive integers.
Convention: `a 0 = 0` is a filler outside the sequence.
Not covered: Sloane's conjecture of Mar 12 2017 that the two lines in the graph are given by the same equations as those of
A283312, and the comments on cycles and on apparently infinite orbits.

## How it is settled
A suitable `m` always exists: a large number `k*a(n-1) + 1` if the last gcd was not 1, a large multiple of `a(n-1)` if it was.
Suppose that a positive integer `m` never occurs. From some index on all terms exceed `m`, so `m` is refused at each step, which
means `gcd(m, a(n-1)) = gcd(a(n-1), a(n-2))`. Write `g(n) = gcd(a(n), a(n-1))`. Then `g(n)` divides both `m` and `a(n-1)`, hence
divides `gcd(m, a(n-1)) = g(n-1)`, and it differs from `g(n-1)` by the rule of the sequence. So the `g(n)` would decrease
forever, which is impossible. This short argument was found while preparing this file; it differs from the seven-step outline
in the entry.

## Earlier work
The theorem is due to N. J. A. Sloane (2017, see the entry). The parent statement said only that the terms are positive and pairwise
distinct, which is immediate from the rule. hermitokatt reported this in review issue 164823; jswiergo, sturdy4days and CydeWeys
confirmed it. Oshinsu has announced in that issue a Lean proof of a quantitative form of the two-line conjecture; that is a
different statement and is not used here.
-/

namespace OMA.S_oeis_a127202_c2

/-- A127202 with offset 1 (and the filler value `a 0 = 0`). -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => sInf {m : ℕ | 0 < m ∧ (∀ k : ℕ, (h : k < n + 3) → 1 ≤ k → a k ≠ m) ∧
      Nat.gcd m (a (n + 2)) ≠ Nat.gcd (a (n + 2)) (a (n + 1))}

theorem main :
    (a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 3 ∧ a 5 = 6 ∧ a 6 = 5 ∧ a 7 = 10) ∧
    (∀ n : ℕ, 3 ≤ n → IsLeast {m : ℕ | 0 < m ∧ (∀ k : ℕ, 1 ≤ k → k < n → a k ≠ m) ∧
      Nat.gcd m (a (n - 1)) ≠ Nat.gcd (a (n - 1)) (a (n - 2))} (a n)) ∧
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a127202_c2
