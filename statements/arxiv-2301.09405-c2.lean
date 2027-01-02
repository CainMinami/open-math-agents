-- corrects: arxiv-2301.09405
import Mathlib

/-!
Convex Hulls of Curves: Volumes and Signatures (C. Amendola, D. Lee, C. Meroni),
https://arxiv.org/abs/2301.09405

Conjecture 3.11: "Let x : [0,1] -> R^d be a Lipschitz path. Then, x is cyclic if and only if
vol(conv(x~)) = alpha^(d)(x~) holds for all restrictions x~ : [a,b] -> R^d of x to a subinterval."

Counterexample: in R^3 there is a Lipschitz path, not contained in any affine plane, for which the volume of
the convex hull equals the top alternating signature on every subinterval, and which is not cyclic. So the "if"
direction of Conjecture 3.11 is false for d = 3, also for paths that span the whole space. The path is piecewise
linear through (1,-1,0), (1,0,0), (0,0,0), (1,0,0), (0,0,0), (0,0,1).

Not treated here: the cases d = 1, 2 and d > 3 for spanning paths, and a version that also asks subpaths to
span the space (here the subpaths on [0,4/5] lie in a plane, where both sides are 0). The "only if" direction is
proved in the paper and is not restated here.
The parent was settled by a path in the plane that stays on a line, where both sides vanish identically.
Model: Definition 2.6 (cyclic = uniform limit of Lipschitz paths with positive augmented determinants) and
Definition 3.2 (signature = 1/d! times the integral of det(x'(t_1),...,x'(t_d)) over a <= t_1 < ... < t_d <= b).
We did not check whether a counterexample is in the literature.
Credit: @pankajarm
-/

open Set MeasureTheory

namespace OMA.S_arxiv_2301_09405_c2

/-- Lipschitz continuity on the parameter interval. -/
def IsLipschitz {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  ∃ K : NNReal, LipschitzOnWith K x (Icc 0 1)

/-- The d-order condition (1): det of the columns (1, x(t_0)), ..., (1, x(t_d)) is positive. -/
def IsOrderPath {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  IsLipschitz x ∧ ∀ t : Fin (d + 1) → ℝ, StrictMono t → (∀ j, t j ∈ Icc (0 : ℝ) 1) →
    0 < (Matrix.of fun i j : Fin (d + 1) => (Fin.cons 1 (x (t j)) : Fin (d + 1) → ℝ) i).det

/-- Cyclic paths are the uniform limits of order paths (Definition 2.6). -/
def IsCyclic {d : ℕ} (x : ℝ → Fin d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : ℝ → Fin d → ℝ, IsOrderPath y ∧ ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) (y t) < ε

/-- Top-level alternating signature of the restriction of `x` to `[a, b]` (Definition 3.2). -/
noncomputable def alternatingSignature {d : ℕ} (x : ℝ → Fin d → ℝ) (a b : ℝ) : ℝ :=
  (Nat.factorial d : ℝ)⁻¹ *
    ∫ t in {t : Fin d → ℝ | StrictMono t ∧ ∀ j, t j ∈ Icc a b},
      (Matrix.of fun i j : Fin d => deriv (fun s => x s i) (t j)).det

theorem main : ∃ x : ℝ → Fin 3 → ℝ, IsLipschitz x ∧
    (∀ (c : Fin 3 → ℝ) (r : ℝ), c ≠ 0 → ∃ t ∈ Icc (0 : ℝ) 1, ∑ i, c i * x t i ≠ r) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (volume (convexHull ℝ (x '' Icc a b))).toReal = alternatingSignature x a b) ∧
    ¬ IsCyclic x := by
  sorry

end OMA.S_arxiv_2301_09405_c2
