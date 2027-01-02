-- corrects: mo-312770-c2
import Mathlib

/-!
# Remainder term in an integral linked to the Riemann zeta function

Source: https://mathoverflow.net/questions/312770

The previous edition mo-312770-c2 kept the printed factor 1 - exp(-m(j+1)t)
and showed only that expression m k N converges to zeta(k) and is therefore
not O(c^{-N}) for any c > 1; it did not determine the constant c(m) or the
asymptotic behavior of the exponentially small remainder
zeta(k) - expression m k N.

This edition keeps the printed sequence expression m k N from mo-312770-c2,
defines zetaInt k via the source integral
(1 / (k - 1)!) * integral_0^infty t^(k - 1) / (exp t - 1) dt
and the true remainder remainder m k N = zetaInt k - expression m k N, and
gives both the exact defining equations for c(m) and the leading asymptotic
of remainder m k N as N -> infty for all integers m >= 1 and k >= 2:

For each m >= 1, there is a unique pair (x_m, y_m) with x_m > 0 and
0 < y_m < pi / 2 satisfying
  exp x_m * cos y_m = 1 + x_m  and  exp x_m * sin y_m = 2 * pi * m + y_m
(equivalently, z_m = x_m - i * y_m satisfies exp z_m - z_m = 1 - 2 * pi * i * m).
Setting c(m) = exp x_m > 1 (which depends only on m, not on k):
1. zetaInt k = (riemannZeta k).re.
2. sqrt N * c(m)^N * remainder m k N -
     2 * Re (((2 * pi * i)^(k - 1) / (k - 1)!) *
       (2 * pi / (exp z_m - 1))^(1 / 2) * exp (-z_m + i * N * y_m)) -> 0.
3. limsup_{N -> infty} |remainder m k N|^(1 / N) = c(m)^(-1).
-/

namespace OMA.S_mo_312770_c3

open Filter Topology MeasureTheory

noncomputable def expression (m k N : ℕ) : ℝ :=
  (1 / ((k - 1).factorial * (N.factorial : ℝ))) *
    ∑ j ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ (N - j) * N.choose j * ((j : ℝ) + 1) ^ N *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1) *
          (1 - Real.exp (-(((m * (j + 1) : ℕ) : ℝ) * t)))

noncomputable def zetaInt (k : ℕ) : ℝ :=
  (1 / ((k - 1).factorial : ℝ)) *
    ∫ t in Set.Ioi (0 : ℝ), t ^ (k - 1) / (Real.exp t - 1)

noncomputable def remainder (m k N : ℕ) : ℝ :=
  zetaInt k - expression m k N

def IsSaddle (m : ℕ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.pi / 2 ∧
  Real.exp p.1 * Real.cos p.2 = 1 + p.1 ∧
  Real.exp p.1 * Real.sin p.2 = 2 * Real.pi * m + p.2

theorem main : ∀ m : ℕ, 1 ≤ m →
    (∃! p : ℝ × ℝ, IsSaddle m p) ∧
    ∀ p : ℝ × ℝ, IsSaddle m p →
      let z : ℂ := ↑p.1 - ↑p.2 * Complex.I
      let c : ℝ := Real.exp p.1
      1 < c ∧
      ∀ k : ℕ, 2 ≤ k →
        zetaInt k = (riemannZeta (k : ℂ)).re ∧
        Tendsto (fun N : ℕ =>
          Real.sqrt (N : ℝ) * c ^ N * remainder m k N -
          2 * (((2 * Real.pi * Complex.I) ^ (k - 1) / ((k - 1).factorial : ℂ)) *
            ((2 * Real.pi : ℂ) / (Complex.exp z - 1)) ^ ((1 : ℂ) / 2) *
            Complex.exp (-z + (N : ℂ) * ↑p.2 * Complex.I)).re)
          atTop (𝓝 0) ∧
        limsup (fun N : ℕ => |remainder m k N| ^ (1 / (N : ℝ))) atTop = c⁻¹ := by
  sorry

end OMA.S_mo_312770_c3
