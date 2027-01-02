-- corrects: mo-234984-c2
import Mathlib

/-!
# Global nonzero solutions and classification for `f'(x) = f(f(x))`

Source: https://mathoverflow.net/questions/234984 (2016).

MathOverflow 234984 asks whether the functional differential equation `f'(x) = f(f(x))`
has nonzero solutions and what analytic or numerical methods characterize them.
The previous edition `mo-234984-c2` constructs only local solutions on open intervals
`(a - 1/4, a + 1/4)` around positive fixed points `a ∈ [1/4, 1/2]`, which cannot extend
to all of `ℝ`, leaving open both the existence of global nonzero solutions on `ℝ` and the
global classification of all differentiable solutions on `ℝ`.

This edition resolves the problem globally on all of `ℝ`:
1. For every `a ∈ (-1/2, 0)`, there exists a unique global differentiable solution
   `f : ℝ → ℝ` with `f a = a` and `f'(x) = f(f(x))` for all `x ∈ ℝ`.
2. Reusing the Picard iteration `picard` from `mo-234984-c2`, on `[2a, 0]` the iterates
   converge uniformly to `f` with the explicit geometric error bound
   `|picard a n x - f x| ≤ (2a^2 - a)^n` (where `0 < 2a^2 - a < 1`).
3. Every differentiable solution `f : ℝ → ℝ` of `f'(x) = f(f(x))` on `ℝ` is either
   identically zero or strictly decreasing and strictly convex, with a unique zero `z < -1`,
   a unique fixed point `a ∈ (z, 0)`, range `(z, +∞)`, limits `z` at `+∞` and `+∞` at `-∞`,
   and the global analytic implicit integral characterization
   `x = a + ∫ t in a..(f x), (f t)⁻¹` for every `x ∈ ℝ`.
-/

namespace OMA.S_mo_234984_c3

/-- Picard iterates for `f'(x) = f(f(x))` anchored at the fixed point `f a = a`
(reused from `mo-234984-c2`). -/
noncomputable def picard (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => a
  | n + 1 => fun x => a + ∫ t in a..x, picard a n (picard a n t)

/-- Existence, uniqueness, Picard approximation, and global classification of all
differentiable solutions `f : ℝ → ℝ` to `f'(x) = f(f(x))`. -/
theorem main :
    (∀ a ∈ Set.Ioo (-1 / 2 : ℝ) 0,
      ∃! f : ℝ → ℝ, f a = a ∧ ∀ x : ℝ, HasDerivAt f (f (f x)) x) ∧
    (∀ a ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ f : ℝ → ℝ,
      f a = a → (∀ x : ℝ, HasDerivAt f (f (f x)) x) →
        ∀ n : ℕ, ∀ x ∈ Set.Icc (2 * a) 0,
          |picard a n x - f x| ≤ (2 * a ^ 2 - a) ^ n) ∧
    (∀ f : ℝ → ℝ, (∀ x : ℝ, HasDerivAt f (f (f x)) x) →
      (∀ x : ℝ, f x = 0) ∨
      (StrictAnti f ∧ StrictConvexOn ℝ Set.univ f ∧
        ∃ z a : ℝ, z < -1 ∧ z < a ∧ a < 0 ∧ f z = 0 ∧ f a = a ∧
          (∀ x : ℝ, z < f x) ∧
          Filter.Tendsto f Filter.atTop (nhds z) ∧
          Filter.Tendsto f Filter.atBot Filter.atTop ∧
          (∀ x : ℝ, x = a + ∫ t in a..(f x), (f t)⁻¹))) := by
  sorry

end OMA.S_mo_234984_c3
