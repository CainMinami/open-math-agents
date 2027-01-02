-- corrects: mo-176691
import Mathlib

/-!
Solve this functional equation with respect to f, https://mathoverflow.net/questions/176691
Credit: @pankajarm
Partial answer for the equation `f(sv) = (s-1) f'(s) / f(s)` near `s = 1`, with a zero of order `m` at `1` modelled
as `f(s) = (s-1)^m g(s)`, `g(1) ≠ 0`, `g` differentiable near `1` with derivative `g'` continuous at `1`:
(1) for every real `v`, if `f` is continuous at `v` and the equation holds for `0 < |s-1| < ε`, then `f(v) = m`
(a necessary condition); (2) for `v = 0` and every `m ≥ 1`, `f(s) = m (1-s)^m` solves the equation for all `s ≠ 1`.
The general solution for `v ≠ 0`, and uniqueness for `v = 0`, are not covered.
-/

namespace OMA.S_mo_176691_c2

theorem main :
    (∀ (v : ℝ) (m : ℕ) (g g' : ℝ → ℝ) (ε : ℝ), 0 < ε →
      (∀ s : ℝ, |s - 1| < ε → HasDerivAt g (g' s) s) → ContinuousAt g' 1 → g 1 ≠ 0 →
      ContinuousAt (fun s : ℝ => (s - 1) ^ m * g s) v →
      (∀ s : ℝ, 0 < |s - 1| → |s - 1| < ε →
        (s * v - 1) ^ m * g (s * v) =
          (s - 1) * deriv (fun t : ℝ => (t - 1) ^ m * g t) s / ((s - 1) ^ m * g s)) →
      (v - 1) ^ m * g v = m) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, s ≠ 1 →
      (m : ℝ) * (1 - s * 0) ^ m =
        (s - 1) * deriv (fun t : ℝ => (m : ℝ) * (1 - t) ^ m) s / ((m : ℝ) * (1 - s) ^ m)) := by
  sorry

end OMA.S_mo_176691_c2
