-- corrects: mo-259119
import Mathlib

namespace OMA.S_mo_259119_c2

/-- The normalized double trigonometric-exponential series from MathOverflow 259119. -/
noncomputable def doubleSum (z x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * z)) *
    ∑' n : ℤ, ∑' m : ℤ,
      Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
        Real.cos ((m : ℝ) * y) * Real.cos ((n : ℝ) * x)

/-- The dual 2D lattice sum obtained from `doubleSum` by 2D Poisson summation. -/
noncomputable def dualLatticeSum (z x y : ℝ) : ℝ :=
  ∑' l : ℤ, ∑' k : ℤ,
    (z ^ 2 + (y + 2 * Real.pi * (k : ℝ)) ^ 2 + (x + 2 * Real.pi * (l : ℝ)) ^ 2) ^
      (-(3 : ℝ) / 2)

/-- Exact 2D Poisson summation identity, convergence, symmetries, positivity,
3D harmonicity, and boundary asymptotics for MathOverflow 259119.

Source: https://mathoverflow.net/questions/259119 (unanswered question by
Hamidouche, score 2, 0 answers, 0 comments).

Corrects `statements/mo-259119.lean` (parent proof PR #202697 by @Interne52105110),
which states only evenness and `2π`-periodicity of the unnormalized nested sum
without convergence, normalization, or any transformation formula. This edition
preserves those parent symmetries and additionally states, for all `z > 0` and
`x, y ∈ ℝ`:
1. Absolute summability of both the original double sum and the dual 2D lattice
   sum (as product sums over `ℤ × ℤ`).
2. The exact 2D Poisson summation identity
   `(1 / (2πz)) ∑_{n,m ∈ ℤ} exp(-z √(m² + n²)) cos(my) cos(nx) =
      ∑_{l,k ∈ ℤ} (z² + (y + 2πk)² + (x + 2πl)²)^(-3/2)`.
3. Strict positivity `0 < doubleSum z x y`.
4. Exact 3D harmonicity of `z * doubleSum z x y` on `{z > 0}`:
   `(∂_z² + ∂_x² + ∂_y²)(z * doubleSum z x y) = 0`.
5. Small-`z` origin asymptotic `z³ * doubleSum z 0 0 → 1` as `z → 0⁺`.
6. Large-`z` asymptotic `2πz * doubleSum z x y → 1` as `z → +∞` for all `x, y`.

Not stated: any finite expression in elementary functions or standard special
functions (the dual series is an absolutely convergent 2D Epstein-type lattice
sum for `z > 0`).

Credit: @Interne52105110, @yhay81. -/
theorem main :
    (∀ z x y : ℝ,
      let S : ℝ → ℝ → ℝ := fun a b =>
        ∑' n : ℤ, ∑' m : ℤ,
          Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
            Real.cos ((m : ℝ) * b) * Real.cos ((n : ℝ) * a)
      S (x + 2 * Real.pi) y = S x y ∧ S (-x) y = S x y ∧
        S x (y + 2 * Real.pi) = S x y ∧ S x (-y) = S x y) ∧
    (∀ z x y : ℝ, 0 < z →
      Summable (fun p : ℤ × ℤ =>
        Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x)) ∧
      Summable (fun p : ℤ × ℤ =>
        (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) ^
          (-(3 : ℝ) / 2)) ∧
      doubleSum z x y = dualLatticeSum z x y ∧
      0 < doubleSum z x y ∧
      deriv (fun u => deriv (fun t => t * doubleSum t x y) u) z +
        deriv (fun u => deriv (fun t => z * doubleSum z t y) u) x +
        deriv (fun u => deriv (fun t => z * doubleSum z x t) u) y = 0) ∧
    Filter.Tendsto (fun z : ℝ => z ^ 3 * doubleSum z 0 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    (∀ x y : ℝ,
      Filter.Tendsto (fun z : ℝ => 2 * Real.pi * z * doubleSum z x y)
        Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_259119_c2
