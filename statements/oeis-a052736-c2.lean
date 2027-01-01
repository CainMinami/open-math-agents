-- corrects: oeis-a052736
import Mathlib

/-!
# OEIS A052736: Mathar's a(n) = n!*A006319(n-1), for n >= 2

Source: https://oeis.org/A052736, https://oeis.org/A006319 and https://oeis.org/A006318
(OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A052736 (offset 0): "E.g.f. [1 -3x -sqrt(1-6x+x^2) -x*(1-x-sqrt(1-6x+x^2)) ]/2."
Data: 0, 0, 2, 24, 384, 8160, 218880, ...
Formula section: "Conjecture: a(n) = n!*A006319(n-1). - R. J. Mathar, Oct 16 2013"

Formalization notes (as in the former edition). In an exponential generating series the factor
n! cancels, so the claim compares the coefficient of x^n of the displayed e.g.f. with
A006319(n-1), the coefficient of x^n of X times the ordinary generating series of A006319.
The square root is the formal branch with constant coefficient one. Multiplication by two
clears the displayed denominator. A006319 gives its ordinary generating function as (1 - X)
times the series for the large Schroeder numbers A006318, whose recurrence is used here.

What changed. The former edition stated the identity of the two series as a whole, which
includes n = 1; there the source tables differ: A052736(1) is zero and A006319(0) is one. This
edition states the identity coefficient by coefficient for every n >= 2, the range named by
the project's review of the former edition. Nothing else changes.
Check: A006319 begins 1, 1, 4, 16, 68, and a(n)/n! = 1, 4, 16, 68 for n = 2, 3, 4, 5.
-/

namespace OMA.S_oeis_a052736_c2

open Finset PowerSeries

def largeSchroeder : ℕ → ℕ
  | 0 => 1
  | n + 1 => largeSchroeder n + ∑ i : Fin (n + 1), largeSchroeder i * largeSchroeder (n - i)

noncomputable def royalSeries : PowerSeries ℚ :=
  (1 - X) * PowerSeries.mk (fun n => (largeSchroeder n : ℚ))

theorem main : ∃ root : PowerSeries ℚ,
    constantCoeff root = 1 ∧ root ^ 2 = 1 - C 6 * X + X ^ 2 ∧
      ∀ n : ℕ, 2 ≤ n → coeff n (C 2 * X * royalSeries) =
        coeff n (1 - C 3 * X - root - X * (1 - X - root)) := by
  sorry

end OMA.S_oeis_a052736_c2
