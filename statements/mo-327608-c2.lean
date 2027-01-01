-- corrects: mo-327608
import Mathlib

/-!
# Measuring how suboptimal control is
https://mathoverflow.net/questions/327608

A literature answer is L. Grüne and J. Pannek, *Practical NMPC suboptimality
estimates along trajectories*, Systems & Control Letters (2009), Proposition 3
and the a posteriori estimate (9).
https://epub.uni-bayreuth.de/id/eprint/5586/1/gruene_pannek_scl_2009.pdf

For a sampled linear system, evaluate the finite-horizon optimum before and
after each implemented action. The largest fraction of stage cost covered by
these decreases certifies performance against the infinite-horizon optimum
at every visited state. This works for arbitrary implemented inputs, including
the first actions of successively reoptimized plans. It requires no optimality
of the implemented trajectory. The comparison concerns objective values.
Nonnegative infinite sums are suprema of prefix costs, allowing divergence.
-/
namespace OMA.S_mo_327608_c2
open scoped ENNReal NNReal

variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (l : X → U → ℝ≥0)

def state (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | n + 1 => A (state x u n) + B (u n)

noncomputable def cost (x : X) (u : ℕ → U) (N : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, (l (state A B x u k) (u k) : ℝ≥0∞)

noncomputable def value (N : ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ u : ℕ → U, cost A B l x u N

noncomputable def total (x : X) (u : ℕ → U) : ℝ≥0∞ :=
  ⨆ N : ℕ, cost A B l x u N

noncomputable def optimum (x : X) : ℝ≥0∞ :=
  ⨅ u : ℕ → U, total A B l x u

def certifies (N : ℕ) (x : X) (u : ℕ → U) (a : ℝ≥0∞) : Prop :=
  a ≤ 1 ∧ ∀ n : ℕ,
    value A B l N (state A B x u (n + 1)) +
      a * l (state A B x u n) (u n) ≤ value A B l N (state A B x u n)

theorem main : ∀ {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
    (A : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (l : X → U → ℝ≥0)
    (N : ℕ) (x : X) (u : ℕ → U),
    (∃ a, certifies A B l N x u a) →
    ∃ α, IsGreatest {a | certifies A B l N x u a} α ∧
      ∀ n : ℕ, let y := state A B x u n
               let J := total A B l y (fun k => u (n + k))
               optimum A B l y ≤ J ∧ α * J ≤ value A B l N y ∧
               value A B l N y ≤ optimum A B l y ∧ (0 < α → J < ⊤) := by sorry

end OMA.S_mo_327608_c2
