-- corrects: arxiv-2105.02686
import Mathlib

/-!
The singularities of Majorana's function u for the Thomas-Fermi equation, https://arxiv.org/abs/2105.02686
Francisco M. Fernandez and Javier Garcia, "On the Majorana solution to the Thomas-Fermi equation".

The question: the authors "conjecture that the singularity closest to origin is a square-root branch point", for the
series of Majorana's function u in powers of 1 - t. Here u solves du/dt = 8 (t u^2 - 1) / (1 - t^2 u), u(1) = 1
(equation (3) of the paper).

Partial answer: let u solve this equation on the open straight segment from the centre 1 to a complex point p, with p
different from 0 and p^3 different from 1. Then `main` says what can happen at p when u has a limit there along the
segment, finite or infinite.
(1) The limit is not infinity: u has no pole and no other blow-up at p.
(2) If u tends to a finite a with p^2 a different from 1, then the derivative of u also has a finite limit.
(3) If u tends to a finite a with p^2 a = 1, then (u(t) - a)^2 / (t - p) tends to 16 (p^3 - 1) / p^5, which is not zero.
So the only singular behaviour left is that of a square root: u(t) - a is of exact order |t - p|^(1/2), exponent 1/2.

What stays open: that u has a limit at the singular point closest to the centre, where this point is, and that it is the
only one on the circle of convergence. The statement is about the limit along the segment, not a full neighbourhood of p.

Modelling: the segment is t = 1 + s (p - 1) with 0 < s < 1; u is a complex function with a complex derivative at these
points, and the denominator 1 - t^2 u is not zero there. The initial value u(1) = 1 is not needed, so it is not assumed.
The parent treated only a model recurrence, without the Thomas-Fermi equation. The square-root type at a zero of the
denominator is the standard picture for movable singularities of first-order equations.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2105_02686_c2

open Filter Topology

/-- The point with parameter `s` on the segment from `1` to `p`. -/
noncomputable def seg (p : ℂ) (s : ℝ) : ℂ := 1 + (s : ℂ) * (p - 1)

/-- `u` solves Majorana's equation at the point `t`, with nonzero denominator. -/
def SolvesAt (u : ℂ → ℂ) (t : ℂ) : Prop :=
  1 - t ^ 2 * u t ≠ 0 ∧ HasDerivAt u (8 * (t * u t ^ 2 - 1) / (1 - t ^ 2 * u t)) t

theorem main : ∀ (u : ℂ → ℂ) (p : ℂ), p ≠ 0 → p ^ 3 ≠ 1 →
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, SolvesAt u (seg p s)) →
    (¬ Tendsto (fun s => ‖u (seg p s)‖) (𝓝[<] 1) atTop) ∧
    (∀ a : ℂ, Tendsto (fun s => u (seg p s)) (𝓝[<] 1) (𝓝 a) →
      (p ^ 2 * a ≠ 1 →
        ∃ b : ℂ, Tendsto (fun s => deriv u (seg p s)) (𝓝[<] 1) (𝓝 b)) ∧
      (p ^ 2 * a = 1 →
        Tendsto (fun s => (u (seg p s) - a) ^ 2 / (seg p s - p)) (𝓝[<] 1)
          (𝓝 (16 * (p ^ 3 - 1) / p ^ 5)) ∧
        16 * (p ^ 3 - 1) / p ^ 5 ≠ 0)) := by sorry

end OMA.S_arxiv_2105_02686_c2
