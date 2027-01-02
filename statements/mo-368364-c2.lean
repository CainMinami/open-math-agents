-- corrects: mo-368364
import Mathlib

/-!
On a degenerate SDE in the unit ball, https://mathoverflow.net/questions/368364
Credit: @pankajarm
The question asks whether, for `c > 0`, the diffusion with generator `A f = (1-|x|²) Δf - c x·∇f` on the unit ball is a time-changed
Brownian motion with drift. Proved at the level of the generator:
(1) inside the ball, `A f = (1-|x|²) (Δf + ∇φ·∇f)` with `φ = (c/2) log (1-|x|²)`; so `A` is the clock factor `1-|x|²` times a
Laplacian with the gradient drift `∇φ` (a drift depending on the position, not a constant one);
(2) `scale n c` is increasing on `(1/2, 1)` and solves the radial equation `(1-r²)(h'' + (n-1)/r h') - c r h' = 0` on `(0, 1)`, so it is a
scale function of the radial part of the process; (3) for `n ≥ 1`, `c ≥ 0` it is bounded near `r = 1` iff `c < 2`.
By Feller's theory (not formalized) (3) gives the threshold in Nawaf Bou-Rabee's comment: for `c ≥ 2` the boundary is not reached.
This is a partial answer: the process, its time change and its boundary behaviour (absorbed or reflected) are not covered.
-/

namespace OMA.S_mo_368364_c2

open InnerProductSpace Laplacian Gradient

/-- Integral of `s^(1-n) (1-s²)^(-c/2)` from `1/2` to `r`. -/
noncomputable def scale (n : ℕ) (c r : ℝ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..r, s ^ (1 - (n : ℝ)) * (1 - s ^ 2) ^ (-c / 2)

theorem main :
    (∀ (n : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ < 1 →
      (1 - ‖x‖ ^ 2) * (Δ f) x - c * inner ℝ x (∇ f x) =
        (1 - ‖x‖ ^ 2) * ((Δ f) x +
          inner ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) => c / 2 * Real.log (1 - ‖y‖ ^ 2)) x) (∇ f x))) ∧
    (∀ (n : ℕ) (c : ℝ), StrictMonoOn (scale n c) (Set.Ioo (1 / 2) 1) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1, (1 - r ^ 2) * (deriv (deriv (scale n c)) r + ((n : ℝ) - 1) / r * deriv (scale n c) r)
        - c * r * deriv (scale n c) r = 0) ∧
    (∀ (n : ℕ) (c : ℝ), 1 ≤ n → 0 ≤ c → (BddAbove (scale n c '' Set.Ioo (1 / 2) 1) ↔ c < 2)) := by sorry

end OMA.S_mo_368364_c2
