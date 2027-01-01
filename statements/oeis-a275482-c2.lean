-- corrects: oeis-a275482
import Mathlib

/-!
# OEIS A275482: is this digit-divisor sequence a permutation of the positive integers?
Source: https://oeis.org/A275482, entry by Eric Angelini and Jean-Marc Falcoz (2016).

The sequence starts with `a(1) = 1` and is extended greedily: `a(n+1)` is the smallest positive
integer not yet in the sequence such that the last digit of `a(n)` plus the first digit of
`a(n+1)` divides the concatenation of `a(n)` and `a(n+1)` (e.g. `a(2) = 2` as `1 + 2 = 3` divides
`12`). The entry states: "It is conjectured that this sequence is a permutation of the
nonnegative numbers."

The earlier statement oeis-a275482 asked for a bijection onto all of `ℕ`, which fails only
because `0` is never a term (community review of PR 35126: the intended claim is that every
positive integer occurs).

How `main` matches the question. The definitions `allowed`, `next`, `history`, `term` are those
of the earlier statement, unchanged: `allowed x y` says that `x % 10` plus the leading decimal digit
of `y` divides `x * 10 ^ (number of digits of y) + y` (the concatenation); `history n` lists
`term n, …, term 0` and `next` picks the least `y ≥ 1` not in the list that is allowed after its
head. So `term n = a(n+1)` (offset shifted from `1` to `0`); these definitions reproduce all
13981 terms of Falcoz's b-file. The offset `a(1) = 1` and the entry's programs, which search only
`k ≥ 1`, show that "nonnegative" is a slip for "positive", so `0` is excluded. `main` says that
`term` is injective, takes only positive values, and takes every positive value: it is a
bijection from the indices onto the positive integers.
Prior work: the conjecture and data are by Angelini and Falcoz (OEIS A275482, b-file
n = 1..13981); the positive-integer reading is from the community review of PR 35126. No public
proof was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a275482_c2

/-- `allowed x y`: the last decimal digit of `x` plus the first decimal digit of `y` divides the
decimal concatenation of `x` and `y`. -/
def allowed (x y : ℕ) : Prop :=
  let ds := Nat.digits 10 y
  x % 10 + ds.getLastD 0 ∣ x * 10^ds.length + y

/-- The next term after the list `used` (most recent term first): the least `y ≥ 1` not in
`used` that is allowed after the head of `used`. -/
noncomputable def next (used : List ℕ) : ℕ :=
  1 + sInf {k : ℕ | k + 1 ∉ used ∧ allowed (used.headD 1) (k + 1)}

/-- `history n` is the list `[term n, …, term 0]`, starting from `[1]`. -/
noncomputable def history : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => let used := history n; next used :: used

/-- `term n` is `a(n+1)` of A275482. -/
noncomputable def term (n : ℕ) : ℕ := (history n).headD 1

/-- The sequence is a permutation of the positive integers: it is injective, all its terms are
positive, and every positive integer is a term. -/
theorem main : Function.Injective term ∧ (∀ n, 0 < term n) ∧ ∀ m, 0 < m → ∃ n, term n = m := by
  sorry

end OMA.S_oeis_a275482_c2
