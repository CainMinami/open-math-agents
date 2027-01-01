-- corrects: arxiv-2502.17274
import Mathlib

/-!
# Sharp parabolic-radius threshold for the Adams-Bashforth-type integrator polynomials

Source: https://arxiv.org/abs/2502.17274
Daopeng Yin and Liquan Mei, *On the Conjecture of Stability Preservation in
Arbitrary-Order Adams-Bashforth-Type Integrators*.
Parent formalization: `statements/arxiv-2502.17274.lean`.

The parent statement (flagged on 2026-12-13, PR #171329) stated only Theorem 1
(zero location of `negativeUnitPolynomial n` and a finite-order zero-free
interval) without addressing the paper's central question about Buvoli's
conjecture and the parabolic stability radius `r = 1 / e`.

On the negative real axis (`λ = -1`), the paper's Theorem `lem:disprove`
derives the generating function `G(t; ζ) = (1 + t) / (exp(-ζ t) - t) - exp(-ζ t)`
and argues that `|t exp(ζ t)| < 1` for all `ζ < 0` and `|t| ≤ 1`, and that
`p̃_n(ζ) → 0` precludes `p̃_n(ζ) > 0` for all `n`; its Table 1 reports maximum
permissible accuracy `n ≤ 30` at `r = 1 / e` (with numerical tolerance `10⁻¹²`)
and `n ≤ 56` at `r = 0.3`.

This corrected edition preserves the parent definitions `scaledPower` and
`negativeUnitPolynomial` and the finite-order zero-free interval verbatim, and
states the exact negative-real-axis parabolic-radius characterization (which
refutes the paper's `lem:disprove` argument and Table 1 threshold):
1. **Exact generating function** (on the absolute-convergence domain `‖t‖ * exp ‖ζ * t‖ < 1`):
   `∑' n, (negativeUnitPolynomial n).eval ζ * t ^ n = (1 + t) / (exp(-ζ t) - t) - exp(-ζ t)`.
2. **Sharp parabolic-radius dichotomy**: for every `r ≥ 0`,
   `(∀ n ≥ 1, 0 < ((negativeUnitPolynomial n).eval (-r)).re) ↔ r ≤ exp (-1)`
   (with imaginary part `0` for all real `r`). In particular, positivity holds
   for all `n ≥ 1` at `r = 1 / e` (including `n = 31`, refuting Table 1's
   `n ≤ 30`) and at `r = 0.3` (refuting `n ≤ 56`), while failing for some
   `n ≥ 1` at every `r > 1 / e`.
3. **Explicit double-pole asymptotic at `r = 1 / e`**: for every `n ≥ 1`,
   `|P_n(-1 / e) * e^(n+1) - (2 * (1 + e) * (n + 1) - (4 * e - 2) / 3)| ≤ 50 * (e / 6) ^ n`.
4. **Counterexample to the `lem:disprove` convergence claim**: for every
   `ζ < 0`, `t = -1` satisfies `‖t‖ ≤ 1` yet `1 < ‖t * exp(ζ * t)‖`.
5. **Parent finite-order zero-free interval** verbatim.

Not covered: the all-roots-real-negative-simple clause of Parent Theorem 1
(already formalized in the parent), the full complex left half-disk
`{z ∈ ℂ : Re z < 0, |z| < 1 / e}` of Buvoli's conjecture (only the negative
real axis `λ = -1` stability boundary is treated here), accuracy-loss
estimates, and the `L²`-stability / PDE application sections.

Credit: @yhay81
-/

open scoped BigOperators

namespace OMA.S_arxiv_2502_17274_c2

noncomputable def scaledPower (k : ℕ) (a : ℂ) : Polynomial ℂ :=
  Polynomial.C (a ^ k / (k.factorial : ℂ)) * Polynomial.X ^ k

noncomputable def negativeUnitPolynomial (n : ℕ) : Polynomial ℂ :=
  (∑ j ∈ Finset.range (n + 1), scaledPower (n - j) ((j : ℂ) + 1)) +
    (∑ j ∈ Finset.range n, scaledPower (n - 1 - j) ((j : ℂ) + 1)) -
    scaledPower n (-1)

theorem main :
    (∀ ζ t : ℂ, ‖t‖ * Real.exp ‖ζ * t‖ < 1 →
      HasSum (fun n : ℕ => (negativeUnitPolynomial n).eval ζ * t ^ n)
        ((1 + t) / (Complex.exp (-ζ * t) - t) - Complex.exp (-ζ * t))) ∧
    (∀ (n : ℕ) (r : ℝ), ((negativeUnitPolynomial n).eval (r : ℂ)).im = 0) ∧
    (∀ r : ℝ, 0 ≤ r →
      ((∀ n : ℕ, 1 ≤ n → 0 < ((negativeUnitPolynomial n).eval ((-r : ℝ) : ℂ)).re) ↔
        r ≤ Real.exp (-1))) ∧
    (∀ n : ℕ, 1 ≤ n →
      |((negativeUnitPolynomial n).eval ((-(Real.exp (-1)) : ℝ) : ℂ)).re *
          Real.exp ((n : ℝ) + 1) -
        (2 * (1 + Real.exp 1) * ((n : ℝ) + 1) - (4 * Real.exp 1 - 2) / 3)| ≤
      50 * (Real.exp 1 / 6) ^ n) ∧
    (∀ ζ : ℝ, ζ < 0 → ∃ t : ℂ, ‖t‖ ≤ 1 ∧ 1 < ‖t * Complex.exp ((ζ : ℂ) * t)‖) ∧
    (∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ)) := by
  sorry

end OMA.S_arxiv_2502_17274_c2
