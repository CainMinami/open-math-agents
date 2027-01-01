-- corrects: oeis-a371113
import Mathlib

/-!
# OEIS A371113: true greedy definition, bridge to bounded simulation, and refutation of Hasler's Conjecture 3

Source: https://oeis.org/A371113 (20 April 2024).
OEIS data are licensed under CC BY-SA 4.0.
Parent formalization: oeis-a371113 (statement PR #37793 and disproof PR #42057
by @rleshner).

Why corrected: The review (2026-12-15) flagged oeis-a371113 because the
parent statement defined only a hand-built bounded bitmap simulation
`firstPair k` (with limit `3*k+1`, `shortThird`, `scan`, and fuel-bounded
`next`) and argued its agreement with A371113 only informally in the
docstring, rather than linking it in Lean to the OEIS entry's actual greedy
definition.

What this file states:
1. All parent simulation definitions (`reverseInto`, `countDigits`, `width`,
   `shortThird`, `scan`, `addThird`, `next`, `advance`, `run`, `firstPair`)
   verbatim.
2. The direct unbounded definition of A371113 (`decDigits`, `IsTriplePal`,
   `IsA371113`): starting at `a 0 = 0`, each `a n` is the least nonnegative
   integer not among `a 0, ..., a (n - 1)` such that when `n % 3 = 2`, the
   concatenation of the base-10 digits of `a (n - 2)`, `a (n - 1)`, and
   `a n` (with `0` written as `[0]`) is a palindrome.
3. Existence and uniqueness of the sequence satisfying `IsA371113`.
4. Hasler's permutation observation (18 April 2024): `a` is bijective on
   the nonnegative integers.
5. Exact formal bridge: `firstPair k = (a (3 * k), a (3 * k + 1))` for all
   `k : Nat`.
6. Counterexample to Hasler's Conjecture 3 (20 April 2024) at `k = 16170`:
   `a 48510 = 32631`, `a 48511 = 32634`, `a 48511 - a 48510 = 3`, and hence
   `¬ ∀ k : Nat, a (3 * k + 1) - a (3 * k) = 1 ∨ a (3 * k + 1) - a (3 * k) = 2`.

Not covered: minimality of `k = 16170` (that no smaller `k` yields a gap of
at least `3`), Conjectures 1 and 2, and the asymptotic formula
`a (3 * k) = 2 * k + o(log k)`.

Credit: @rleshner, @yhay81
-/

namespace OMA.S_oeis_a371113_c2

/-- Append the reversed, zero-padded, width-w decimal expansion of n to acc. -/
def reverseInto : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w+1, n, acc => reverseInto w (n/10) (10*acc + n%10)

/-- Decimal width, counting zero as one digit. -/
def countDigits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel+1, n => if n < 10 then 1 else countDigits fuel (n/10) + 1

def width (n : ℕ) : ℕ := countDigits n n

/-- Try the possible completion widths up to the length of the prefix. -/
def shortThird (b used limit : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | n+1, rem, place, suffix, power =>
    let d := rem / place
    let r := rem % place
    let c := d * power + suffix
    if d != 0 && b < c && c ≤ limit && !(used.testBit c) &&
        r == reverseInto n r 0 then some c
    else shortThird b used limit n r (place/10) c (10*power)

/-- Exhaustive fallback giving the least available palindrome completion in [start, limit]. -/
def scan (p w used : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | c, fuel+1 =>
    let v := p * 10^(width c) + c
    if !(used.testBit c) && v == reverseInto (w+width c) v 0 then some c
    else scan p w used (c+1) fuel

/-- Insert the least usable third entry into the finite bitmap if it lies within the bound. -/
def addThird (limit used a b : ℕ) : ℕ :=
  let p := a * 10^(width b) + b
  let w := width a + width b
  match shortThird b used limit w p (10^(w-1)) 0 1 with
  | some c => used ||| (1 <<< c)
  | none =>
    let c := reverseInto w p 0 + 10^w
    if c > limit then used
    else
      match scan p w used (max c (b+1)) (limit+1-max c (b+1)) with
      | some z => used ||| (1 <<< z)
      | none => used

/-- Choose the next unused entry at or above x. -/
def next (used : ℕ) : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, fuel+1 => if used.testBit x then next used (x+1) fuel else x

def advance (limit : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let b := next s.2 (s.1+1) (limit+1)
  let used := addThird limit s.2 s.1 b
  (next used (b+1) (limit+1), used)

def run (limit : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, s => s
  | k+1, s => run limit k (advance limit s)

def firstPair (k : ℕ) : ℕ × ℕ :=
  let limit := 3*k+1
  let s := run limit k (0,0)
  (s.1, next s.2 (s.1+1) (limit+1))

/-- Big-endian base-10 digits of `n`, with `0` represented as `[0]`. -/
def decDigits (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- Whether the concatenated decimal digits of `(a, b, c)` form a palindrome. -/
def IsTriplePal (a b c : ℕ) : Prop :=
  let ds := decDigits a ++ decDigits b ++ decDigits c
  ds.reverse = ds

/-- Direct greedy specification of OEIS A371113. -/
def IsA371113 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧
  ∀ n : ℕ,
    let prev := (List.range n).map a
    a n ∉ prev ∧
    (n % 3 = 2 → IsTriplePal (a (n - 2)) (a (n - 1)) (a n)) ∧
    (∀ c : ℕ, c < a n →
      c ∈ prev ∨ (n % 3 = 2 ∧ ¬ IsTriplePal (a (n - 2)) (a (n - 1)) c))

theorem main :
    (∃ a : ℕ → ℕ, IsA371113 a) ∧
    (∀ a b : ℕ → ℕ, IsA371113 a → IsA371113 b → a = b) ∧
    (∀ a : ℕ → ℕ, IsA371113 a → Function.Bijective a) ∧
    (∀ a : ℕ → ℕ, IsA371113 a → ∀ k : ℕ, firstPair k = (a (3 * k), a (3 * k + 1))) ∧
    (∀ a : ℕ → ℕ, IsA371113 a →
      a 48510 = 32631 ∧ a 48511 = 32634 ∧ a 48511 - a 48510 = 3) ∧
    (∀ a : ℕ → ℕ, IsA371113 a →
      ¬ ∀ k : ℕ, a (3 * k + 1) - a (3 * k) = 1 ∨ a (3 * k + 1) - a (3 * k) = 2) := by
  sorry

end OMA.S_oeis_a371113_c2
