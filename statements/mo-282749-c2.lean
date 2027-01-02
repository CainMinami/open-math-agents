-- corrects: mo-282749
import Mathlib

/-!
# A two-timescale iteration for a stationary point on the diagonal

Source: https://mathoverflow.net/questions/282749
Credit: @dzako (question)

Let `F : ℝⁿ × ℝⁿ → ℝ` be nonnegative, not convex in `x` and not convex in `y`, and differentiable
in its first variable. The asker wants a point `θ` with `∇₁F(θ, θ) = 0`, and proposes: for fixed
`y` minimize `g(x) = F(x, y)`, then update `y ← x̂`, combined into the two-timescale iteration
`x_{t+1} = x_t - α_t ∇₁F(x_t, y_t)`, `y_{t+1} = (1 - β_t) y_t + β_t x_t`, with `β_t / α_t → 0`.
The final question asks whether this algorithm is guaranteed to find such a `θ`.

What was corrected (issue #273905): the original edition transcribed the post's first update with
a plus sign, `x_{t+1} = x_t + α_t ∇₁F(x_t, y_t)`, which is gradient ascent and does not implement
"Step 1: minimize `g(x) = F(x, y)`" that the iteration is meant to combine; the merged disproof
uses exactly that sign (the ascent step runs off to infinity). This edition uses the descent sign
the post's own Step 1 calls for. It also makes explicit what "Suppose I want to find a point `θ`"
presupposes: such a diagonal stationary point exists (so a disproof cannot rest on there being
none). Everything else is as in the original edition: positive step sizes with `β_t / α_t → 0`,
and "find `θ`" means the pair `(x_t, y_t)` converges to `(θ, θ)` with `∇₁F(θ, θ) = 0`.
-/

namespace OMA.S_mo_282749_c2

open Filter Topology

abbrev Space (n : ℕ) := Fin n → ℝ

/-- The gradient of `F` in its first variable, by coordinate partial derivatives. -/
noncomputable def grad₁ {n : ℕ} (F : Space n → Space n → ℝ)
    (x y : Space n) : Space n := fun i =>
  deriv (fun t : ℝ => F (x + Pi.single i t) y) 0

/-- The two-timescale iteration, with the gradient-descent sign in the fast update. -/
noncomputable def iterate {n : ℕ} (F : Space n → Space n → ℝ) (α β : ℕ → ℝ)
    (init : Space n × Space n) : ℕ → Space n × Space n
  | 0 => init
  | t + 1 =>
    let (x, y) := iterate F α β init t
    (x - α t • grad₁ F x y, (1 - β t) • y + β t • x)

/-- The iteration is guaranteed to find a stationary point on the diagonal. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ F : Space n → Space n → ℝ,
      (∀ x y, 0 ≤ F x y) →
      (¬ ∀ y, ConvexOn ℝ Set.univ (fun x => F x y)) →
      (¬ ∀ x, ConvexOn ℝ Set.univ (F x)) →
      (∀ y, Differentiable ℝ (fun x => F x y)) →
      (∃ θ, grad₁ F θ θ = 0) →
      ∀ α β : ℕ → ℝ, (∀ t, 0 < α t) → (∀ t, 0 < β t) →
      Tendsto (fun t => β t / α t) atTop (𝓝 0) →
      ∀ init, ∃ θ, grad₁ F θ θ = 0 ∧ Tendsto (iterate F α β init) atTop (𝓝 (θ, θ)) := by
  sorry

end OMA.S_mo_282749_c2
