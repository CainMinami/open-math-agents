-- corrects: arxiv-2404.00479
import Mathlib

/-!
Sharp regularity estimates for 0-order p-Laplacian evolution problems, https://arxiv.org/abs/2404.00479
Credit: @Harry-Jing

What the source asks. M. Bonforte and A. Salort study u_t(x,t) = ∫ J(x-y) |u(y,t)-u(x,t)|^(p-2) (u(y,t)-u(x,t)) dy,
on the whole space (Cauchy problem) and on bounded open sets (Dirichlet and Neumann problems). They prove that
bounded solutions preserve the spatial regularity of the initial datum only up to a certain order, and they conjecture
that this order is optimal when p is not an integer (abstract; introduction; the Corollary titled
Almost sharp regularity when 1 < p is not an integer, whose class is C^{[p]-1, ω} in space with ω(ρ) = max(ρ, ρ^(p-2)); supported there by numerical
simulations only).

What this edition states. The conjectured optimality for 2 < p < 3, the range in which that class is C^{1,p-2}: the
Hölder exponent p-2 of the spatial gradient cannot be raised, even for C^∞ kernels and C^∞ data. In every dimension
n ≥ 1, for Ω the whole space and for every nonempty bounded open Ω, there are an admissible C^∞ kernel J, a C^∞ datum u₀
with all derivatives bounded, a global bounded classical solution u starting from u₀, and a fixed point x₀ of Ω, such
that at every time t > 0 and in every neighbourhood of x₀ the function u(·,t) is not of class C^{1,α}, for any α > p-2.
For integer p (for example p = 2) the paper shows that C^∞ regularity is preserved, so the loss is real.

Kind: a partial answer to the conjecture (its sharpness half, for 2 < p < 3). The conjecture is the paper's; the example
and its proof are this edition's own. That u(·,t) does belong to C^{1,p-2} is the paper's theorem and is not restated.
The statement asserts that such a solution exists; uniqueness of solutions is not restated either.

Not covered: 1 < p < 2 and non-integer p > 3; the optimality of the time regularity; the Dirichlet problem. For Ω the
whole space the datum built here is bounded and periodic, so it lies in L^∞ but in no L^q with q finite (the paper's
boundedness theorem admits L^∞ data, its existence theorem for p > 2 is stated for finite q); for bounded Ω the problem is the Neumann problem and the datum lies in every L^q(Ω).

The earlier statement was only Lemma 4.1 of the paper, an elementary inequality between real numbers.

Conventions. The space is EuclideanSpace ℝ (Fin n). The integral over Ω gives the Cauchy problem for Ω = univ and the
Neumann problem for bounded Ω. Time is the second argument of u; values of u outside Ω or at negative times are
irrelevant. Powers are real powers of absolute values, with positive exponent p-2.
-/

namespace OMA.S_arxiv_2404_00479_c2

open MeasureTheory Set
open scoped ContDiff NNReal

/-- The Euclidean space of dimension `n`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The kernels admitted in the paper, in the smooth case: `J` is `C^∞`, compactly supported, nonnegative, positive at
the origin and of integral one. -/
structure IsKernel {n : ℕ} (J : Space n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ J
  compactSupport : HasCompactSupport J
  nonneg : ∀ x, 0 ≤ J x
  pos_zero : 0 < J 0
  integral_eq_one : ∫ x, J x = 1

/-- The 0-order `p`-Laplacian with kernel `J` on `Ω`, applied to a function `w` at the point `x`:
`∫_Ω J(x-y) |w(y)-w(x)|^(p-2) (w(y)-w(x)) dy`. -/
noncomputable def zeroOrderPLaplacian {n : ℕ} (p : ℝ) (J : Space n → ℝ) (Ω : Set (Space n)) (w : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∫ y in Ω, J (x - y) * (|w y - w x| ^ (p - 2) * (w y - w x))

/-- `u` is a global bounded classical solution of `u_t = zeroOrderPLaplacian p J Ω u` in `Ω × (0,∞)` with initial datum
`u₀`: it is jointly continuous on `Ω × [0,∞)`, bounded there, equal to `u₀` at time zero, and it is differentiable in
time and satisfies the equation at every point of `Ω` and every positive time. -/
structure IsSolution {n : ℕ} (p : ℝ) (J : Space n → ℝ) (Ω : Set (Space n)) (u₀ : Space n → ℝ)
    (u : Space n → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : Space n × ℝ => u q.1 q.2) (Ω ×ˢ Ici 0)
  bounded : ∃ M : ℝ, ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → |u x t| ≤ M
  initial : ∀ x ∈ Ω, u x 0 = u₀ x
  equation : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => u x s) (zeroOrderPLaplacian p J Ω (fun y => u y t) x) t

/-- `f` is of class `C^{1,α}` on the open set `U`: it is differentiable there and its derivative is Hölder continuous
with exponent `α` and some finite constant. -/
def IsC1Holder {n : ℕ} (α : ℝ≥0) (f : Space n → ℝ) (U : Set (Space n)) : Prop :=
  DifferentiableOn ℝ f U ∧ ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ f) U

/-- Optimality, for `2 < p < 3`, of the order of spatial regularity preserved by the 0-order `p`-Laplacian flow. The
second conjunct is the condition `(H_J)` which the paper imposes for the Neumann problem. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℝ, 2 < p → p < 3 → ∀ Ω : Set (Space n),
    (Ω = univ ∨ (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty)) →
    ∃ (J u₀ : Space n → ℝ) (u : Space n → ℝ → ℝ) (x₀ : Space n),
      IsKernel J ∧
      (∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ Ω, κ ≤ ∫ y in Ω, J (x - y)) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ M) ∧
      IsSolution p J Ω u₀ u ∧
      x₀ ∈ Ω ∧
      ∀ t : ℝ, 0 < t → ∀ r : ℝ, 0 < r → ∀ α : ℝ≥0, p - 2 < α →
        ¬ IsC1Holder α (fun x => u x t) (Metric.ball x₀ r ∩ Ω) := by sorry

end OMA.S_arxiv_2404_00479_c2
