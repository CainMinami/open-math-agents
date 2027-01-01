-- corrects: oeis-a026765
import Mathlib

/-!
# A026765: Voznyy's generating function, Mathar's recurrence and Kotesovec's asymptotics

Source: https://oeis.org/A026765 and https://oeis.org/A026758
Credit: @pankajarm

A026765 (Clark Kimberling), offset 0: a(n) = Sum_{k=0..n} T(n,k), T given by A026758.

A026758 (Clark Kimberling): Triangular array T read by rows: T(n,0)=T(n,n)=1 for n >= 0; for n >= 2 and
1 <= k <= n-1, T(n,k) = T(n-1,k-1) + T(n-2,k-1) + T(n-1,k) if n is odd and 1 <= k <= (n-1)/2, else
T(n,k) = T(n-1,k-1) + T(n-1,k).

The formula section of A026765 (read on 2027-01-01, revision 15 of the entry) says:

  Conjecture: G.f.: -(1-2*x-5*x^2+10*x^3 - sqrt(1-10*x^2+29*x^4-20*x^6) )/(2*x*(1-2*x-5*x^2+10*x^3)).
  - Maksym Voznyy, Aug 11 2009
  Conjecture: (n+1)*a(n) -2*a(n-1) +2*(-5*n+3)*a(n-2) +12*a(n-3) +(29*n-71)*a(n-4) -10*a(n-5)
  +20*(-n+5)*a(n-6)=0. - R. J. Mathar, Jun 30 2013
  Conjecture: a(n) ~ (2+sqrt(5) + (-1)^n*(2-sqrt(5))) * 5^(n/2) / sqrt(2*Pi*n). - Vaclav Kotesovec,
  Feb 12 2014

The problem text of the site asks for all three conjectures.

Earlier edition. The edition oeis-a026765 states Voznyy's conjecture only. Its statement is by @VirtualMe64
(pull request 32652 of lefttosolve2/open-math-agents, merged 2026-11-28), and it was proved by @VirtualMe64
(pull request 37832, merged 2026-11-28); the proof file now on main (credit line @VirtualMe64) landed on
2026-12-28 in commit 9c00dcad41 with the site receipt of Cameron-Lyons. This edition keeps the definitions and
the statement of that edition word for word (the first conjunct of main below, with its cleared form
(1 - 2x)(1 - 5x^2) Y^2 = (1 + 2x)(1 - x^2) for Y = 1 + 2x G(x), in which Y(0) = 1 picks the branch of the
square root). That conjunct is their result, not claimed here. What this edition adds is the statement and
proof of the conjectures of Mathar (the second conjunct) and Kotesovec (the third conjunct).

Earlier work. Search of the issues and pull requests of lefttosolve2/open-math-agents for a026765 and a026758
(2027-01-01): pull requests 32652 and 37832 above; pull request 38139 (SSmurf, open, 2026-11-28), another proof
of the generating function; review issues 315906 (Cameron-Lyons, 2026-12-18) and 335532 (drdedge, 2026-12-22)
on oeis-a026767, the running sums of this entry. For oeis-a026767, Mathar's order-7 recurrence was proved in
Lean by @jleguina (pull request 44527, merged 2026-11-28) by differentiating the square-root relation; the file
proofs/oeis-a026767.lean now on main (landed 2026-12-30 with the site receipt of Cameron-Lyons) says it is
adapted from that proof. It proves no recurrence for A026765 itself and no asymptotic statement; the proof of
this edition reuses its operator X d/dX and the rules for it, with credit. GitHub
code search for A026765, A026758 and oeis_a026765 in Lean files found no related code. I found no earlier
Lean proof of the conjectures of Mathar or Kotesovec for this entry. The mathematics used is classical: the
recurrence follows from the algebraic generating function by differentiation, and the asymptotics follow from
the factorisation of the even part, sqrt((1-x)/((1-4x)(1-5x))) = sqrt((1-x)/(1-4x)) / sqrt(1-5x), by the
Darboux method (dominated convergence of the Cauchy product with the coefficients C(2m,m) (5/4)^m of
1/sqrt(1-5x)) and Stirling's formula. I do not claim that method as new.

Conventions:
* `triangle`, `prefixSum`, `rowSum` and `rowGF` are the definitions of the edition oeis-a026765, word for
  word: `triangle n k` is T(n,k) extended by zero to all integer k, and `rowSum n` is a(n).
* Mathar's recurrence is stated as an identity of integers for every n >= 6, the smallest n for which
  a(n-6) is a term of the entry. (With a(m) = 0 for m < 0 the left side equals 1, 2, -6, -8, 5 at
  n = 0, ..., 4 and 0 at n = 5.) The coefficients are written as in the problem text of the site:
  -2(5n-3) = 2(-5n+3) and -20(n-5) = 20(-n+5).
* Kotesovec's conjecture is stated with `Asymptotics.IsEquivalent` along `Filter.atTop`, the meaning of ~ in
  Mathlib (a(n) - f(n) = o(f(n))). Here 5^(n/2) is the real power `(5 : ℝ) ^ ((n : ℝ) / 2)`, sqrt is
  `Real.sqrt` and Pi is `Real.pi`.
-/

namespace OMA.S_oeis_a026765_c2

/-- Kimberling's triangle A026758, extended by zero to all integer column indices.
On odd rows the extra diagonal contribution is made on the left half. -/
def triangle : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 ∨ k = 1 then 1 else 0
  | n + 2, k => triangle (n + 1) (k - 1) + triangle (n + 1) k +
      (if n % 2 = 1 ∧ 2 * k ≤ (n + 1 : ℕ) then triangle n (k - 1) else 0)

/-- Sum of the values with indices from zero inclusive to m exclusive. -/
def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => prefixSum f m + f m

/-- Row sums of Kimberling's triangle, OEIS A026765. -/
def rowSum (n : ℕ) : ℕ := prefixSum (fun k => triangle n k) (n + 1)

open PowerSeries

/-- Ordinary generating function of the row sums. -/
def rowGF : PowerSeries ℚ := PowerSeries.mk (fun n => (rowSum n : ℚ))

/-- Voznyy's generating function (August 2009, the statement of oeis-a026765 by @VirtualMe64, with units
cleared), Mathar's recurrence (June 2013) and Kotesovec's asymptotics (February 2014). -/
theorem main :
    ((1 - 2 * X) * (1 - 5 * X ^ 2) * (1 + 2 * X * rowGF) ^ 2 =
      (1 + 2 * X) * (1 - X ^ 2)) ∧
    (∀ n : ℕ, 6 ≤ n →
      ((n : ℤ) + 1) * (rowSum n : ℤ) - 2 * (rowSum (n - 1) : ℤ)
        - 2 * (5 * (n : ℤ) - 3) * (rowSum (n - 2) : ℤ) + 12 * (rowSum (n - 3) : ℤ)
        + (29 * (n : ℤ) - 71) * (rowSum (n - 4) : ℤ) - 10 * (rowSum (n - 5) : ℤ)
        - 20 * ((n : ℤ) - 5) * (rowSum (n - 6) : ℤ) = 0) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (rowSum n : ℝ))
      (fun n : ℕ => (2 + Real.sqrt 5 + (-1) ^ n * (2 - Real.sqrt 5)) * (5 : ℝ) ^ ((n : ℝ) / 2) /
        Real.sqrt (2 * Real.pi * n)) := by
  sorry

end OMA.S_oeis_a026765_c2
