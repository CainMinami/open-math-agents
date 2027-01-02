-- corrects: mo-438749-c2
import Mathlib

/-!
Power series representation of the reciprocal of the modified Bessel function of the second kind.
Source: https://mathoverflow.net/questions/438749

For non-integer `ν > -1/2` and `x > 0`, `I_s(x)` and `K_ν(x)` are defined by DLMF 10.25.2 and
10.27.4: `K_ν(x) = (π / (2 sin(ν π))) * (I_{-ν}(x) - I_ν(x))`.

In `mo-438749-c2`, the statement only asserted the existential claim that there exist some
double-series coefficients `c` and some radius `r > 0` for which the expansion holds on `(0, r)`,
omitting both an explicit/recursive formula for the coefficients and the region of convergence.
Here we expand `1 / K_ν(x)` around `x = 0` in the two variables `u = (x/2)^2` and
`v = (x/2)^(2|ν|)` with prefactor `(x/2)^|ν|`, define the coefficients `recipCoeff ν m n` by an
explicit Cauchy-product recursion (built from the normalized series coefficients `normP`, `normQ`
of `I_{-|ν|}` and `I_{|ν|}`), and determine the exact radius of unconditional convergence
`convRadius ν > 0`: the double series sums to `(besselK ν x)⁻¹` for every `0 < x < convRadius ν`
and fails to be summable for every `x ≥ convRadius ν`.
-/
namespace OMA.S_mo_438749_c3

/-- Coefficient `(n! * Γ(n + s + 1))⁻¹` in the power series for `I_s`. -/
noncomputable def besselCoeff (s : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * Real.Gamma (n + s + 1))⁻¹

/-- Modified Bessel function of the first kind `I_s(x)` for `x > 0` (DLMF 10.25.2). -/
noncomputable def besselI (s x : ℝ) : ℝ :=
  (x / 2) ^ s * ∑' n : ℕ, besselCoeff s n * ((x / 2) ^ 2) ^ n

/-- Modified Bessel function of the second kind `K_ν(x)` for non-integer `ν` and `x > 0`
(DLMF 10.27.4). -/
noncomputable def besselK (ν x : ℝ) : ℝ :=
  Real.pi / (2 * Real.sin (ν * Real.pi)) * (besselI (-ν) x - besselI ν x)

/-- Normalized coefficient `p_k(a) = Γ(1 - a) / (k! * Γ(k + 1 - a))` of `P_a(z)`. -/
noncomputable def normP (a : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (1 - a) * besselCoeff (-a) k

/-- Normalized coefficient `q_k(a) = Γ(1 - a) / (k! * Γ(k + 1 + a))` of `Q_a(z)`. -/
noncomputable def normQ (a : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (1 - a) * besselCoeff a k

/-- Entire function `P_a(z) = ∑_{k=0}^∞ p_k(a) z^k` on `ℂ`. -/
noncomputable def seriesP (a : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (normP a k : ℂ) * z ^ k

/-- Entire function `Q_a(z) = ∑_{k=0}^∞ q_k(a) z^k` on `ℂ`. -/
noncomputable def seriesQ (a : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (normQ a k : ℂ) * z ^ k

/-- Recursively defined normalized double-series coefficients `d(a, m, n)` satisfying
`(P_a(u) - v Q_a(u)) * ∑_{m,n} d(a, m, n) u^m v^n = 1`. -/
noncomputable def recipNormCoeff (a : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | m + 1, 0 =>
      - ∑ i ∈ Finset.range (m + 1), normP a (i + 1) * recipNormCoeff a (m - i) 0
  | 0, n + 1 =>
      normQ a 0 * recipNormCoeff a 0 n
  | m + 1, n + 1 =>
      (∑ i ∈ Finset.range (m + 2), normQ a i * recipNormCoeff a (m + 1 - i) n) -
      (∑ i ∈ Finset.range (m + 1), normP a (i + 1) * recipNormCoeff a (m - i) (n + 1))
termination_by m n => (n, m)

/-- Explicit recursive double-series coefficients for `1 / K_ν(x)`:
`1 / K_ν(x) = ∑_{m,n} recipCoeff ν m n * (x/2)^|ν| * ((x/2)^2)^m * ((x/2)^(2|ν|))^n`. -/
noncomputable def recipCoeff (ν : ℝ) (m n : ℕ) : ℝ :=
  (2 / Real.Gamma |ν|) * recipNormCoeff |ν| m n

/-- Exact radius of unconditional convergence `R(ν)` of the double series for `1 / K_ν(x)` on
`(0, ∞)`: the supremum of all `x > 0` such that `P_|ν|(z) - w Q_|ν|(z) ≠ 0` on the closed polydisc
`‖z‖ ≤ (x/2)^2`, `‖w‖ ≤ (x/2)^(2|ν|)`. -/
noncomputable def convRadius (ν : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧
    ∀ z : ℂ, ‖z‖ ≤ (x / 2) ^ 2 → (x / 2) ^ (2 * |ν|) * ‖seriesQ |ν| z‖ < ‖seriesP |ν| z‖}

theorem main :
    ∀ ν : ℝ, -(1 / 2) < ν → (∀ k : ℤ, ν ≠ (k : ℝ)) →
      0 < convRadius ν ∧
      (∀ x : ℝ, 0 < x → x < convRadius ν →
        HasSum (fun p : ℕ × ℕ ↦
          recipCoeff ν p.1 p.2 * (x / 2) ^ |ν| *
            ((x / 2) ^ 2) ^ p.1 * ((x / 2) ^ (2 * |ν|)) ^ p.2)
          (besselK ν x)⁻¹) ∧
      (∀ x : ℝ, convRadius ν ≤ x →
        ¬ Summable (fun p : ℕ × ℕ ↦
          recipCoeff ν p.1 p.2 * (x / 2) ^ |ν| *
            ((x / 2) ^ 2) ^ p.1 * ((x / 2) ^ (2 * |ν|)) ^ p.2)) := by
  sorry

end OMA.S_mo_438749_c3
