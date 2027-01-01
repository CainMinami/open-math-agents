-- corrects: oeis-a077026
import Mathlib

/-!
# OEIS A077026: Irwin's formula with the missing term, a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k))

Source: https://oeis.org/A077026 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @xor2k).

A077026 (offset 1): "a(n) = Sum_{k=1..n} floor(n/k + 1)-floor(n/k + 1/2)."
Data: 1, 2, 2, 4, 3, 5, 5, 6, 6, 8, 6, 10, 9, 9, 9, 13, ...
Formula section: "Conjecture: Let f(a,b)=1, if (a+b) mod |a-b| != (a mod |a-b|)+(b mod |a-b|),
and 0 otherwise. a(n) = Sum_{k=1..n-1} 1-f(n,k). - Benedict W. J. Irwin, Sep 22 2016"

Conventions (as in the former edition): offset 1 as in OEIS, so n >= 1. The summand of a(n) is
floor(n/k + 1) - floor(n/k + 1/2) with n/k real division and Int.floor, summed over k = 1..n
in the integers. f takes integer arguments, |a-b| is the integer absolute value and mod is
Int.emod, which for a positive modulus is the usual nonnegative remainder; in the conjecture
|n-k| = n-k > 0 for 1 <= k <= n-1. For n = 1 the sum Sum_{k=1..n-1} is empty
(Finset.Icc 1 0).

What changed. As literally printed the formula is false: the k = n term of a(n) equals 1 and
the printed sum stops at n - 1, so the two sides differ by exactly 1 for every n (at n = 1:
1 against the empty sum 0). This edition adds the missing term: a(n) = 1 + Sum_{k=1..n-1}
(1 - f(n,k)), the correction named in the former edition's own remark and by the project's
review of it. Nothing else changes.
Check at n = 4: a(4) = 4, and 1 - f(4,k) = 1, 1, 1 for k = 1, 2, 3 (moduli 3, 2, 1).
-/

namespace OMA.S_oeis_a077026_c2

/-- `a(n) = Sum_{k=1..n} (floor(n/k + 1) - floor(n/k + 1/2))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (⌊(n : ℝ) / k + 1⌋ - ⌊(n : ℝ) / k + 1 / 2⌋)

/-- `f(a,b) = 1` if `(a+b) mod |a-b| ≠ (a mod |a-b|) + (b mod |a-b|)`, and `0` otherwise. -/
def f (x y : ℤ) : ℤ :=
  if (x + y) % |x - y| ≠ x % |x - y| + y % |x - y| then 1 else 0

/-- For every `n ≥ 1`, `a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k))`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), (1 - f (n : ℤ) (k : ℤ)) := by
  sorry

end OMA.S_oeis_a077026_c2
