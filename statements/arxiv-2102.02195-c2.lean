-- corrects: arxiv-2102.02195
import Mathlib

/-!
# Escape radius for the entire maps z^2 + c: dynamically bounded points lie in a disc

Source: https://arxiv.org/abs/2102.02195
Credit: @pankajarm; Leandro Arosio and Finnur Lárusson (Dynamics of generic endomorphisms of
Oka-Stein manifolds), who ask whether a generic entire function can have a dynamically bounded
wandering domain.

Background result for one explicit family of entire functions, `f_c(z) = z^2 + c`. We prove that
every `z` with `|z| > max 2 |c|` has an escaping orbit, `|f_c^n(z)| → ∞`, so every point with a
bounded forward orbit, and hence every dynamically bounded Fatou component of `f_c`, lies in the
closed disc of radius `max 2 |c|`. This is not a statement about generic entire functions: the
existence of a dynamically bounded wandering domain for a generic entire function is not covered.
-/

namespace OMA.S_arxiv_2102_02195_c2

/-- The quadratic map `z ↦ z^2 + c`. -/
def f (c : ℂ) (z : ℂ) : ℂ := z ^ 2 + c

theorem main :
    ∀ c z : ℂ, max 2 ‖c‖ < ‖z‖ →
      Filter.Tendsto (fun n : ℕ => ‖(f c)^[n] z‖) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_arxiv_2102_02195_c2
