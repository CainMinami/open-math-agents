-- corrects: oeis-a241017
import Mathlib

/-!
# A241017: Sierpiński's S constant, the constant term of the sum of r(k)/k

Source: https://oeis.org/A241017
Credit: @Harry-Jing

What the source asks. A241017 is the constant S `which appears in a series involving the function r(n), defined as
the number of representations of the positive integer n as a sum of two squares`; its formula section records
`Sum_{k=1..n} r(k)/k = Pi*(log(n) + S) + O(n^(-1/2))`, `S = log(4*Pi^3*exp(2*gamma) / Gamma(1/4)^4)` and
`S = gamma + beta'(1) / beta(1)`, where beta is Dirichlet's beta function.

What this edition states. The entry's own question, answered: S is defined from the series, as the limit of
`(1/Pi) * Sum_{k=1..n} r(k)/k - log n`, where r(k) counts the ordered pairs of integers (a, b) with a^2 + b^2 = k.
The theorem says that the sum satisfies the recorded asymptotic formula with error O(n^(-1/2)) (so that the limit
really exists), and that the constant S defined in this way has the two closed forms above. The result is classical:
W. Sierpiński (1908); see S. R. Finch, Mathematical Constants, Section 2.10, and
https://mathworld.wolfram.com/SierpinskiConstant.html. The entry states these formulas as facts, it contains no open
conjecture.

What the earlier statement got wrong. It took the closed form with the Gamma function as the definition of S and only
rewrote its logarithm; the function r(n) and the series did not occur in it.

What is not covered. The decimal digits of S, the integral formula, the lemniscate form, Coffey's formula, and the
Masser-Gramain constant (whose conjectured value 1 + S was disproved by Melquiond, Nowak and Zimmermann).

Conventions. The sum runs over k = 1, ..., n. Signs and order matter in r(k), so r(1) = 4. The beta function is the
Mathlib L-function (analytically continued to the whole plane) of the nontrivial Dirichlet character modulo 4. The
third part is an equality of complex numbers, because that L-function is complex valued.
-/

namespace OMA.S_oeis_a241017_c2

open Filter Asymptotics

/-- The number `r(k)` of representations of `k` as a sum of two squares: the number of ordered pairs of integers
`(a, b)` with `a ^ 2 + b ^ 2 = k`. -/
noncomputable def r (k : ℕ) : ℕ :=
  Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (k : ℤ)}

/-- The sum of `r(k) / k` over `k = 1, ..., n`. -/
noncomputable def sumR (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (r k : ℝ) / (k : ℝ)

/-- Sierpiński's constant `S`, defined from the series: the limit of `(1 / π) * ∑ k ≤ n, r(k) / k - log n`. -/
noncomputable def sierpinskiS : ℝ :=
  limUnder atTop (fun n : ℕ => sumR n / Real.pi - Real.log (n : ℝ))

/-- Dirichlet's beta function: the L-function of the nontrivial Dirichlet character modulo 4. -/
noncomputable def dirichletBeta : ℂ → ℂ :=
  DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))

theorem main :
    ((fun n : ℕ => sumR n - Real.pi * (Real.log (n : ℝ) + sierpinskiS))
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ))) ∧
      sierpinskiS =
        Real.log (4 * Real.pi ^ 3 * Real.exp (2 * Real.eulerMascheroniConstant) / Real.Gamma (1 / 4) ^ 4) ∧
      (sierpinskiS : ℂ) =
        (Real.eulerMascheroniConstant : ℂ) + deriv dirichletBeta 1 / dirichletBeta 1 := by
  sorry

end OMA.S_oeis_a241017_c2
