-- corrects: arxiv-2512.18121
import Mathlib

/-!
# Closed forms for parametric and Euler-Apery-like central binomial series

Source: https://arxiv.org/abs/2512.18121 (Ce Xu, *Contour Integration and
Cyclotomic Apery-Like Series Involving Generalized Binomial Coefficients*,
Question 4.2, Section 5, Theorem 5.2, Corollaries 5.3 and 5.4, Remark 5.5,
and the special-value identities following Remark 5.5).
Credit: @marcusbuffett (parent PR #127174), @yhay81.

Why this corrected edition exists: the parent statement
`statements/arxiv-2512.18121.lean` (flagged 2026-12-13, PR #179251) only
rewrites the series of Question 4.2 as `Gamma a ^ q` times the regularized
generalized hypergeometric function `regularizedHGFun`, which is term-by-term
identical to the defining series and provides no closed form.

This corrected edition preserves the parent hypergeometric identity verbatim
and additionally states:
1. **Question 4.2 at `x = 1` for all `a > 0` and all `q >= 1`**:
   - the exact Beta/Gamma closed form `(4.7)`:
     `sum_{n>=0} C(2n, n) / ((n + a) 4^n) = Gamma(a)^2 4^a / (2 Gamma(2a)) = sqrt(pi) Gamma(a) / Gamma(a + 1/2)`,
   - identification of `hurwitzZetaDiff a 0` with `deriv (log o Gamma) (a + 1/2) - deriv (log o Gamma) a`
     and `(Complex.digamma (a + 1/2) - Complex.digamma a).re`,
   - absolute convergence of all Hurwitz-zeta differences
     `hurwitzZetaDiff a j = sum_{n>=0} (1/(n+a)^(j+1) - 1/(n+a+1/2)^(j+1))`,
   - the exact finite recurrence for every `q >= 1`:
     `q * realAperySum a (q + 1) = sum_{j=0}^{q-1} hurwitzZetaDiff a j * realAperySum a (q - j)`,
     together with the explicit `q = 2` and `q = 3` closed forms in terms of
     `Gamma`, digamma, and Hurwitz-zeta differences.
2. **Closed forms in `x` for Question 4.2 at `a = 1/2` (`q = 1`) and `a = 1` (`q = 1, 2`)**:
   `2 arcsin(sqrt x) / sqrt x` for `x in (0, 1]`, and
   `2 (1 - sqrt(1 - x)) / x` and `4 (1 - sqrt(1 - x) + log((1 + sqrt(1 - x)) / 2)) / x`
   for `x in [-1, 1] \ {0}`.
3. **Theorem 5.2 (`thm-AFSN3`)**: for every `m >= 2` and
   `|x| <= (m - 1)^(m - 1) / m^m` (excluding the boundary endpoint
   `m = 2, x = -1/4` where `1 - G_2(1/4) = -1`), there is a unique
   Fuss-Catalan root `u = G_m(-x) in (1/2, m/(m-1)]` solving `u = 1 - x u^m`;
   it satisfies the logarithmic identity
   `sum_{n>=1} C(mn, n) (-x)^n / n = m log u`, and for every `p >= 1` the
   exact multiple-polylogarithm closed form of `thm-AFSN3` holds. The Remark 5.5
   case `m = 1, x in (-1/2, 1)` with `u = (1 + x)^(-1)` is also stated.
4. **Corollary 5.3 (`cor-cthm-ases-p-1`)**: the `p = 1` specialization
   `-m Li_2(1 - u) - (m^2 / 2) log(u)^2` for all `m >= 2` (and `m = 1, x in (-1/2, 1)`).
5. **Corollary 5.4 (`equ-cor-anotherexa`), its `p = 1, 2` evaluations, and `Li_2(1/2)`**:
   the `m = 2` central binomial formulas for all `p >= 1` and `x in (-1, 1]`,
   the explicit `p = 1` formula for all `x in [-1, 1]` (including `x = -1`),
   the explicit `p = 2` formula for `x in (-1, 1]`, and
   `Li_2(1/2) = pi^2 / 12 - log(2)^2 / 2`.

Conventions: `zetaPrefixOnes N r` defines the finite multiple harmonic sum
`zeta_N({1}_r) = sum_{N >= n_1 > ... > n_r >= 1} 1/(n_1 ... n_r)` by recursion,
and `mpolyLogOnes k r z = sum_{n>=1} zeta_{n-1}({1}_r) z^n / n^k`.
At `x = 0` we rely on Lean's convention `Real.log 0 = 0` and `0 ^ 0 = 1`.

Not covered: whether Question 4.2 admits a closed form in terms of Gamma,
digamma, and multiple Hurwitz zeta functions for arbitrary `a in C \ Z_{<=0}`,
general `q >= 1`, and `x != 1`; the `m = 2, x = -1` endpoint of Corollary 5.4
for `p >= 2`; Theorem 4.1 (`thm-general-CAS`) and the contour-integral
cyclotomic evaluations of Sections 2-4.
-/

open scoped BigOperators
open Complex

namespace OMA.S_arxiv_2512_18121_c2

/-- Parent coefficient definition verbatim. -/
noncomputable def aperyCoefficient (a : ℂ) (q n : ℕ) : ℂ :=
  (n.centralBinom : ℂ) / ((n + a) ^ q * 4 ^ n)

/-- Real `x = 1` parametric Apery-like sum `sum_{n>=0} C(2n, n) / ((n + a)^q 4^n)`. -/
noncomputable def realAperySum (a : ℝ) (q : ℕ) : ℝ :=
  ∑' n : ℕ, (n.centralBinom : ℝ) / (((n : ℝ) + a) ^ q * 4 ^ n)

/-- Hurwitz-zeta difference `sum_{n>=0} (1/(n + a)^(j + 1) - 1/(n + a + 1/2)^(j + 1))`. -/
noncomputable def hurwitzZetaDiff (a : ℝ) (j : ℕ) : ℝ :=
  ∑' n : ℕ, (1 / ((n : ℝ) + a) ^ (j + 1) - 1 / ((n : ℝ) + a + 1 / 2) ^ (j + 1))

/-- Multiple harmonic sum `zeta_N({1}_r) = sum_{N >= n_1 > ... > n_r >= 1} 1/(n_1 ... n_r)`. -/
noncomputable def zetaPrefixOnes : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, r + 1 => zetaPrefixOnes N (r + 1) + zetaPrefixOnes N r / ((N : ℝ) + 1)

/-- Single-variable multiple polylogarithm `Li_{k, {1}_r}(z) = sum_{n>=1} zeta_{n-1}({1}_r) z^n / n^k`. -/
noncomputable def mpolyLogOnes (k r : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, zetaPrefixOnes n r * z ^ (n + 1) / ((n : ℝ) + 1) ^ k

/-- The Fuss-Catalan root condition selecting the principal branch `u = G_m(t)`. -/
def IsFussCatalanRoot (m : ℕ) (t u : ℝ) : Prop :=
  (1 / 2 : ℝ) < u ∧ u ≤ (m : ℝ) / ((m : ℝ) - 1) ∧ u = 1 + t * u ^ m

/-- Right-hand side of Theorem 5.2 (`thm-AFSN3`). -/
noncomputable def afsn3RHS (m p : ℕ) (x u : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range p, ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (k - j + 1),
    ((-1 : ℝ) ^ (l + k) * ((j : ℝ) + 1) * (m : ℝ) ^ (j + 1) /
      (((p - 1 - k).factorial : ℝ) * ((k - j - l).factorial : ℝ))) *
    Real.log |x| ^ (p - 1 - k) * Real.log |1 - u| ^ (k - j - l) *
    (mpolyLogOnes (l + 2) j (1 - u) + (m : ℝ) * mpolyLogOnes (l + 1) (j + 1) (1 - u)))

theorem main :
    -- (0) Parent theorem verbatim
    (∀ (a x : ℂ) (q : ℕ), (∀ n : ℕ, a ≠ -(n : ℂ)) → 0 < q → ‖x‖ ≤ 1 →
      HasSum (fun n : ℕ => aperyCoefficient a q n * x ^ n)
        (Gamma a ^ q * regularizedHGFun
          ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x)) ∧
    -- (1) Question 4.2 exact x = 1 closed form (4.7) and all-q Gamma / Hurwitz-zeta recurrence
    (∀ a : ℝ, 0 < a →
      HasSum (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) * 4 ^ n))
        (Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a))) ∧
      Real.Gamma a ^ 2 * 4 ^ a / (2 * Real.Gamma (2 * a)) =
        Real.sqrt Real.pi * Real.Gamma a / Real.Gamma (a + 1 / 2) ∧
      HasDerivAt (fun x : ℝ => Real.log (Real.Gamma (x + 1 / 2)) - Real.log (Real.Gamma x))
        (hurwitzZetaDiff a 0) a ∧
      hurwitzZetaDiff a 0 = (digamma ((a : ℂ) + 1 / 2) - digamma (a : ℂ)).re ∧
      (∀ j : ℕ, Summable (fun n : ℕ =>
        1 / ((n : ℝ) + a) ^ (j + 1) - 1 / ((n : ℝ) + a + 1 / 2) ^ (j + 1))) ∧
      (∀ q : ℕ, 1 ≤ q →
        Summable (fun n : ℕ => (n.centralBinom : ℝ) / (((n : ℝ) + a) ^ q * 4 ^ n)) ∧
        (q : ℝ) * realAperySum a (q + 1) =
          ∑ j ∈ Finset.range q, hurwitzZetaDiff a j * realAperySum a (q - j)) ∧
      realAperySum a 2 = realAperySum a 1 * hurwitzZetaDiff a 0 ∧
      realAperySum a 3 =
        realAperySum a 1 * (hurwitzZetaDiff a 0 ^ 2 + hurwitzZetaDiff a 1) / 2) ∧
    -- (2) Explicit x-dependent closed forms for Question 4.2 at a = 1/2 and a = 1
    (∀ x : ℝ, 0 < x → x ≤ 1 →
      HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1 / 2) * 4 ^ n))
        (2 * Real.arcsin (Real.sqrt x) / Real.sqrt x)) ∧
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → x ≠ 0 →
      HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1) * 4 ^ n))
        (2 * (1 - Real.sqrt (1 - x)) / x) ∧
      HasSum (fun n : ℕ => (n.centralBinom : ℝ) * x ^ n / (((n : ℝ) + 1) ^ 2 * 4 ^ n))
        (4 * (1 - Real.sqrt (1 - x) + Real.log ((1 + Real.sqrt (1 - x)) / 2)) / x)) ∧
    -- (3) Theorem 5.2 (thm-AFSN3) for all m >= 2 (and Remark 5.5 for m = 1)
    (∀ (m : ℕ), 2 ≤ m → ∀ x : ℝ,
      |x| ≤ ((m : ℝ) - 1) ^ (m - 1) / (m : ℝ) ^ m →
      ¬ (m = 2 ∧ x = -(1 / 4 : ℝ)) →
      ∃! u : ℝ, IsFussCatalanRoot m (-x) u ∧
        HasSum (fun n : ℕ => ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1))
          ((m : ℝ) * Real.log u) ∧
        (∀ p : ℕ, 1 ≤ p →
          HasSum (fun n : ℕ =>
            ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
            (afsn3RHS m p x u)) ∧
        -- (4) Corollary 5.3 (cor-cthm-ases-p-1)
        HasSum (fun n : ℕ =>
          ((m * (n + 1)).choose (n + 1) : ℝ) * (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
          (-(m : ℝ) * mpolyLogOnes 2 0 (1 - u) - (m : ℝ) ^ 2 / 2 * Real.log u ^ 2)) ∧
    (∀ x : ℝ, -(1 / 2 : ℝ) < x → x < 1 →
      (∀ p : ℕ, 1 ≤ p →
        HasSum (fun n : ℕ => (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ (p + 1))
          (afsn3RHS 1 p x (1 + x)⁻¹)) ∧
      2 * mpolyLogOnes 2 0 (-x) + 2 * mpolyLogOnes 2 0 (x / (1 + x)) +
        Real.log (1 + x) ^ 2 = 0) ∧
    -- (5) Corollary 5.4 (equ-cor-anotherexa), explicit p = 1 and p = 2, and Li_2(1/2)
    (∀ x : ℝ, -1 < x → x ≤ 1 →
      let w := (Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1)
      let u := 2 / (1 + Real.sqrt (1 + x))
      (∀ p : ℕ, 1 ≤ p →
        HasSum (fun n : ℕ =>
          ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ (p + 1) * 4 ^ (n + 1)))
          (afsn3RHS 2 p (x / 4) u)) ∧
      HasSum (fun n : ℕ =>
        ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * 4 ^ (n + 1)))
        (2 * Real.log (4 / |x| * |w|) * (mpolyLogOnes 2 0 w + Real.log u ^ 2) -
          2 * mpolyLogOnes 3 0 w + 4 * mpolyLogOnes 2 1 w - 8 / 3 * Real.log u ^ 3)) ∧
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      HasSum (fun n : ℕ =>
        ((n + 1).centralBinom : ℝ) * (-x) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * 4 ^ (n + 1)))
        (-2 * mpolyLogOnes 2 0 ((Real.sqrt (1 + x) - 1) / (Real.sqrt (1 + x) + 1)) -
          2 * Real.log (2 / (1 + Real.sqrt (1 + x))) ^ 2)) ∧
    mpolyLogOnes 2 0 (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  sorry

end OMA.S_arxiv_2512_18121_c2
