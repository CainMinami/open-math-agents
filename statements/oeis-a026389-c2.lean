-- corrects: oeis-a026389
import Mathlib

/-!
# A026389: Mathar's recurrence for the string count (completing edition)

Source: https://oeis.org/A026389 and https://oeis.org/A026386
Credit: @pankajarm

Entry name: "a(n) = number of integer strings s(0),...,s(n) counted by array T in A026386 that have
s(n)=4; also a(n) = T(2n,n-2)." A026386's comment: T(n, k) is the number of integer strings
s(0), ..., s(n) with s(0) = 0, s(n) = n - 2k, s(i) odd for odd i, and |s(i) - s(i-1)| <= 1.
The strings counted by a(n) have length 2n + 1 (the array's row 2n). Conjecture (R. J. Mathar, May 29
2013): (n+2)a(n) + 4(-3n-2)a(n-1) + 2(24n-19)a(n-2) + 4(-18n+43)a(n-3) + 35(n-4)a(n-4) = 0. The site
text asks for a proof with the exact range of n.

Parent: `oeis-a026389` on main, statement and proof by @hermitokatt. It uses the second description,
a(n) = T(2n, n-2) with T given by its recurrence, and checks the string count only numerically. This
edition adds the strings of the entry's name.

This edition. `Str n` is the set of strings s(0), ..., s(n) (functions on `Fin (n+1)`) with s(0) = 0,
s(i) odd for odd i and |s(i) - s(i-1)| <= 1; `cnt n t` counts those with s(n) = t; `A n = cnt (2n) 4`.
`main` states
1. the parent's theorem (the recurrence for `a`, n >= 6), kept word for word;
2. A026386's comment: `cnt n (n - 2k) = T n k` for all k <= n;
3. `A n = a n` for n >= 2 (the offset), and `A 0 = A 1 = 0` (no string of length 1 or 3 ends at 4);
4. the recurrence for the count `A`, for every n >= 4, that is for every n at which all its terms
   are defined when the count is extended by A 0 = A 1 = 0. With the offset 2, n >= 6 is the range
   where all terms are entries of the sequence.

Scope: the whole site question for the count of the entry's name.

Earlier work: the parent (above); the array and the comment are the entry's (Clark Kimberling).
-/

namespace OMA.S_oeis_a026389_c2

/-- The array `T` of A026386: `T(n,0) = T(n,n) = 1`; for `1 ≤ k ≤ n-1`,
`T(n,k) = T(n-1,k-1) + T(n-1,k)` if `n` is even and
`T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k-1)` if `n` is odd.
Entries with `k > n` are set to `0`; they are never used by the entries with `k ≤ n`. -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 1 then 1 else 0
  | n + 2, k =>
    if k = 0 ∨ k = n + 2 then 1
    else if n + 2 < k then 0
    else if (n + 2) % 2 = 0 then T (n + 1) (k - 1) + T (n + 1) k
    else T (n + 1) (k - 1) + T (n + 1) k + T n (k - 1)

/-- A026389: `a(n) = T(2n, n-2)`. -/
def a (n : ℕ) : ℤ := T (2 * n) (n - 2)

/-- The strings s(0), ..., s(n) of A026386: s(0) = 0, s(i) odd for odd i, |s(i) - s(i-1)| <= 1. -/
def Str (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {s | s 0 = 0 ∧ ∀ i : Fin n, (Odd ((i : ℕ) + 1) → Odd (s i.succ)) ∧ |s i.succ - s i.castSucc| ≤ 1}

/-- The number of those strings with s(n) = t. -/
noncomputable def cnt (n : ℕ) (t : ℤ) : ℕ := Set.ncard {s | s ∈ Str n ∧ s (Fin.last n) = t}

/-- A026389 as named: the number of strings s(0), ..., s(2n) of A026386 with s(2n) = 4. -/
noncomputable def A (n : ℕ) : ℕ := cnt (2 * n) 4

theorem main :
    (∀ n : ℕ, 6 ≤ n →
      ((n : ℤ) + 2) * a n + 4 * (-3 * (n : ℤ) - 2) * a (n - 1) + 2 * (24 * (n : ℤ) - 19) * a (n - 2) +
        4 * (-18 * (n : ℤ) + 43) * a (n - 3) + 35 * ((n : ℤ) - 4) * a (n - 4) = 0) ∧
    (∀ n k : ℕ, k ≤ n → (cnt n ((n : ℤ) - 2 * k) : ℤ) = T n k) ∧
    (∀ n : ℕ, 2 ≤ n → (A n : ℤ) = a n) ∧ A 0 = 0 ∧ A 1 = 0 ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 2) * A n + 4 * (-3 * (n : ℤ) - 2) * A (n - 1) + 2 * (24 * (n : ℤ) - 19) * A (n - 2) +
        4 * (-18 * (n : ℤ) + 43) * A (n - 3) + 35 * ((n : ℤ) - 4) * A (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a026389_c2
