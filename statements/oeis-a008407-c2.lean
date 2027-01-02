-- corrects: oeis-a008407
import Mathlib

/-!
# A008407 : minimal width of an admissible n-tuple grows at least like n log log n

Source: https://oeis.org/A008407
Credit: @pankajarm

## The entry
Name: 'Minimal difference s(n) between beginning and end of n consecutive large primes
(n-tuplet) permitted by divisibility considerations.' Formula: 's(k), k >= 2, is smallest s such
that there exist B = {b_1, b_2, ..., b_k} with s = b_k - b_1 and such that for all primes p <= k,
not all residues modulo p are represented by B.'
Comment (Charles R Greathouse IV, Apr 19 2012): 'a(n) >> n log log n; in particular, for any
eps > 0, there is an N such that a(n) > (e^gamma - eps) n log log n for all n > N. Probably N can be
chosen as 1; the actual rate of growth is larger. Can a larger growth rate be established? Perhaps
a(n) ~ n log n.'

## What is stated
This is BACKGROUND: the growth claim 'a(n) >> n log log n' of the 2012 comment, with the constant
1 - eps instead of e^gamma - eps. A finite set `B` of integers is admissible if for every prime `p`
some residue class modulo `p` contains no element of `B`; `a n` is the least difference between the
largest and smallest element of an admissible set with exactly `n` elements (offset 1, as in the
entry). `main` says
1. for every `n ≥ 1` the minimum is attained, by an admissible set of `n` integers (so `a n` is not
   a junk value);
2. as in the formula of the entry, only the primes `p ≤ |B|` matter for admissibility;
3. `a 1, ..., a 6` are `0, 2, 6, 8, 12, 16`, the first six terms of the entry;
4. the explicit bound `n (log log n - 4) ≤ a n` for every `n ≥ 2` (it has content only when
   `log log n > 4`);
5. for every `ε > 0` there is an `N` with `a n > (1 - ε) n log log n` for all `n > N`.

Not covered: the constant `e^gamma` of the comment (only the constant 1 is reached), the larger
growth rate the comment asks for, `a(n) ~ n log n`, and all the conjectures of Zhi-Wei Sun in the
entry, among them (i) and (ii) that the parent file meant to state.

## How it is settled
Sieve by the primes up to `x`. With `Q` the product of these primes, the Chinese remainder theorem
gives one shift that moves all missed classes to 0, so a shifted admissible set consists of integers
coprime to `Q`. An interval of `w + 1` integers has at most `φ(Q) ((w + 1)/Q + 1)` of those, and
`Q / φ(Q) ≥ 1 + 1/2 + ... + 1/x ≥ log (x + 1)` by the Euler product. Hence
`n log (x + 1) ≤ a n + 1 + Q` with `Q ≤ 4 ^ x`; take `x` to be the integer part of
`log n / log 4`. The six values use the primes 2, 3, 5, 7 and explicit tuples.

## Earlier work
The parent states conjectures (i) and (ii) of Sun, but its `Admissible` asks for a missed residue `r`
without requiring `r < p`; then `r = p` always works, every finite set is admissible, and the parent
was refuted through that slip (pull request 39941 by julianibarz, who says so openly), which
says nothing about the conjectures. Here the missed residue is an element of `ZMod p`, and the value
`a 5 = 12` rules the slip out. The growth bound is an elementary sieve argument and is
known: the entry itself asserts a stronger form of it.
-/

namespace OMA.S_oeis_a008407_c2

/-- For every prime `p`, some residue class modulo `p` contains no element of `B`. -/
def Admissible (B : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ b ∈ B, (b : ZMod p) ≠ r

/-- `B` is nonempty and its largest element minus its smallest element is `s`. -/
def Spans (B : Finset ℤ) (s : ℕ) : Prop :=
  ∃ h : B.Nonempty, B.max' h - B.min' h = s

/-- The least difference between the largest and the smallest element of an admissible set of
exactly `n` integers. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ B : Finset ℤ, B.card = n ∧ Admissible B ∧ Spans B s}

/-- Attainment, reduction to primes up to the size, first values, and the two growth bounds. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ B : Finset ℤ, B.card = n ∧ Admissible B ∧ Spans B (a n)) ∧
    (∀ B : Finset ℤ, Admissible B ↔
      ∀ p : ℕ, p.Prime → p ≤ B.card → ∃ r : ZMod p, ∀ b ∈ B, (b : ZMod p) ≠ r) ∧
    (a 1 = 0 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 8 ∧ a 5 = 12 ∧ a 6 = 16) ∧
    (∀ n : ℕ, 2 ≤ n → n * (Real.log (Real.log n) - 4) ≤ a n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N < n →
      (1 - ε) * (n * Real.log (Real.log n)) < a n) := by
  sorry

end OMA.S_oeis_a008407_c2
