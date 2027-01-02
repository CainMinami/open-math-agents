-- corrects: oeis-a114851
import Mathlib

/-!
# A114851: lambda calculus terms of size n (binary encoding), counted

Source: https://oeis.org/A114851
Credit: @pankajarm

The entry. A114851 (offset 0), Number of lambda calculus terms of size n, where size(lambda x.M)
= 2 + size(M), size(M N) = 2 + size(M) + size(N), and size(V) = 1 + i for a variable V bound by
the i-th enclosing lambda (corresponding to a binary encoding). Data 0, 0, 1, 1, 2, 2, 4, 5, 10,
... G.f. (Michael Somos, Jan 28 2014) ( 1 - x - x^2 + x^3 - sqrt((1 + x - x^2 - x^3)^2 - 4*(x -
2*x^3 + x^4)) ) / (2*(x^2 - x^3)). Conjecture (R. J. Mathar, Mar 04 2015): the recurrence of the
second conjunct below.

Earlier edition. The parent oeis-a114851 (statement credited to @vivanpoddar; its proof is on the
upstream default branch) takes the entry's generating function as the definition of a(n) (`R`, `S`
and `a` below, word for word) and proves Mathar's recurrence for its coefficients. The source
clause it leaves out is the count itself: that the coefficients count the lambda terms named in
the entry. The first conjunct below supplies it; the second is the parent's statement word for
word; only the first is new.

What is stated. Terms are written with de Bruijn indices, free variables allowed, as the site
text says (the entry's a(2) = 1 is the lone variable of index 1). `Term.var k` is the variable of
de Bruijn index k + 1 (bound by the (k+1)-th enclosing lambda, or free), of size 1 + (k + 1);
`Term.lam M` is lambda x.M, of size 2 + size M; `Term.app M N` is M N, of size 2 + size M + size N.
`count n` is the number of terms of size `n`. (1) `count n = a n` for every `n`. (2) The parent's
recurrence, `n ≥ 6`.

Earlier work. No Lean count of these terms was found on the lanes' branches or in the upstream
files read on 2027-01-01; the proof of (1) is new (the terms of size n + 2 split into a variable,
abstractions and applications, so their series Y satisfies Y = x^4/(1-x) + x^2 Y + Y^2, and so
does the entry's series; the root with constant term 0 is unique).
-/

namespace OMA.S_oeis_a114851_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 + 2 * X ^ 5 + X ^ 6

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A114851: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 2)
    ((1 - X - X ^ 2 + X ^ 3 - S)
      * (2 - 2 * X : PowerSeries ℚ)⁻¹)

/-- Lambda terms with de Bruijn indices: `var k` is the variable of index k + 1. -/
inductive Term where
  | var (k : ℕ)
  | lam (M : Term)
  | app (M N : Term)

/-- The size of the entry's binary encoding. -/
def Term.size : Term → ℕ
  | var k => 1 + (k + 1)
  | lam M => 2 + M.size
  | app M N => 2 + M.size + N.size

/-- The number of lambda terms of size `n`. -/
noncomputable def count (n : ℕ) : ℕ := Set.ncard {t : Term | t.size = n}

theorem main :
    (∀ n : ℕ, (count n : ℚ) = a n) ∧
    (∀ n : ℕ, 6 ≤ n →
      ((n : ℚ) + 2) * a n + (-2 * (n : ℚ) - 2) * a (n - 1) + (-(n : ℚ) + 2) * a (n - 2)
        + (4 * (n : ℚ) - 8) * a (n - 3) + (-5 * (n : ℚ) + 18) * a (n - 4)
        + (2 * (n : ℚ) - 8) * a (n - 5) + ((n : ℚ) - 6) * a (n - 6) = 0) := by
  sorry

end OMA.S_oeis_a114851_c2
