-- corrects: mo-370501-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/370501

This edition corrects `mo-370501-c2`, which proved only a formal power series
reversion without establishing convergence or equality with the actual real
inverse of the Riemann zeta function on `s > 1`.

Reusing the regular-part definition `regular`, the Stieltjes polynomial
recurrence (`weight`, `row`, `f`), and the formal reversion setup from
`mo-370501-c2`, this statement establishes:
1. On `(1, ∞)`, `riemannZeta` is real-valued, strictly decreasing, and bijects
   `(1, ∞)` onto `(1, ∞)`.
2. The Stieltjes constants `stieltjes n` are real, with
   `stieltjes 0 = Real.eulerMascheroniConstant`, and give the Laurent expansion
   of `riemannZeta` around `s = 1`.
3. Each polynomial `f n` depends only on variables `1, ..., n` (with vanishing
   quadratic term `f 1 = 0`), satisfies the recurrence via `row`, and satisfies
   the closed Lagrange-inversion formula
   `f n = (-1)^n * (n! / (n + 1)) * [X^n] Dpoly^(n + 1)`.
4. There exists `A > max 1 (stieltjes 0)` such that for every real `a > A` and
   the unique `s > 1` with `riemannZeta s = a`, the series
   `1 + ∑_{n=0}^∞ (-1)^n * f_n(γ₁, ..., γₙ) / (n! * (a - γ₀)^(n + 1))`
   converges to `s`.
-/

namespace OMA.S_mo_370501_c3

open PowerSeries
open scoped PowerSeries

noncomputable section

/-- The real-valued Riemann zeta function on `s > 1` (extended by taking the real part). -/
def zetaReal (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

/-- The regular part `ζ(s) - 1 / (s - 1)` of the Riemann zeta function at `s = 1`. -/
def regular (s : ℂ) : ℂ :=
  if s = 1 then Real.eulerMascheroniConstant else riemannZeta s - 1 / (s - 1)

/-- The `n`-th Stieltjes constant `γₙ` as a real number. -/
def stieltjes (n : ℕ) : ℝ := ((-1 : ℂ) ^ n * iteratedDeriv n regular 1).re

/-- Polynomial coefficients of `D(x) = 1 + ∑_{m ≥ 1} (-1)^m γₘ / m! * x^(m + 1)`. -/
def weight : ℕ → MvPolynomial ℕ ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => MvPolynomial.C ((-1 : ℚ) ^ (n + 1) / (n + 1).factorial) * MvPolynomial.X (n + 1)

/-- Recurrence table computing `[t^n] Q^k` as a polynomial in the Stieltjes constants. -/
def row : ℕ → ℕ → MvPolynomial ℕ ℚ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ∑ j ∈ Finset.range (n + 1), weight j * row n (j + k)

/-- The `n`-th Stieltjes reversion polynomial `f(γ₁, ..., γₙ)`. -/
def f (n : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.C ((-1 : ℚ) ^ n * n.factorial) * row (n + 1) 1

/-- The universal polynomial power series `Dpoly(X) = ∑ wⱼ X^j`. -/
def Dpoly : (MvPolynomial ℕ ℚ)⟦X⟧ := PowerSeries.mk weight

/-- The specialized power series `D(X)` evaluated at the Stieltjes constants. -/
def D : ℝ⟦X⟧ := PowerSeries.mk fun j => MvPolynomial.aeval stieltjes (weight j)

/-- The formal reciprocal shift `t = x / D(x)`. -/
def reciprocal : ℝ⟦X⟧ := X * D⁻¹

theorem main :
    (∀ s : ℝ, 1 < s → (riemannZeta (s : ℂ)).im = 0) ∧
    StrictAntiOn zetaReal (Set.Ioi 1) ∧
    Set.BijOn zetaReal (Set.Ioi 1) (Set.Ioi 1) ∧
    AnalyticAt ℂ regular 1 ∧
    stieltjes 0 = Real.eulerMascheroniConstant ∧
    (∀ n : ℕ, (stieltjes n : ℂ) = (-1 : ℂ) ^ n * iteratedDeriv n regular 1) ∧
    HasFPowerSeriesAt regular
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => (-1 : ℂ) ^ n * (stieltjes n : ℂ) / n.factorial)) 1 ∧
    (∀ n : ℕ, ∀ i ∈ (f n).vars, 1 ≤ i ∧ i ≤ n) ∧
    (∀ n : ℕ, f n =
      MvPolynomial.C ((-1 : ℚ) ^ n * (n.factorial : ℚ) / (n + 1 : ℚ)) *
        PowerSeries.coeff n (Dpoly ^ (n + 1))) ∧
    (∃ Q : ℝ⟦X⟧,
      reciprocal.subst Q = X ∧
      Q.subst reciprocal = X ∧
      coeff 0 Q = 0 ∧
      (∀ n k : ℕ, coeff n (Q ^ k) = MvPolynomial.aeval stieltjes (row n k)) ∧
      (∀ n : ℕ, coeff (n + 1) Q =
        (-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) / n.factorial)) ∧
    (∃ A : ℝ, max 1 (stieltjes 0) < A ∧
      ∀ a : ℝ, A < a → ∀ s : ℝ, 1 < s → riemannZeta (s : ℂ) = (a : ℂ) →
        HasSum
          (fun n : ℕ =>
            (-1 : ℝ) ^ n * MvPolynomial.aeval stieltjes (f n) /
              ((n.factorial : ℝ) * (a - stieltjes 0) ^ (n + 1)))
          (s - 1)) := by
  sorry

end

end OMA.S_mo_370501_c3
