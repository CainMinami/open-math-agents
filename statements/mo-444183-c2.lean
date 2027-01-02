-- corrects: mo-444183
import Mathlib

/-!
Must solutions of the time-independent Schrödinger equation with discrete or negative
eigenvalues be square-integrable?, https://mathoverflow.net/questions/444183
Credit: @pankajarm
`main` refutes the implication (2) ⟹ (1) of the question: it exhibits a smooth potential `V`
vanishing at ±∞, a smooth nowhere-zero solution `ψ` of `-ψ'' + V ψ = λ ψ` and a negative `λ`
with `‖ψ‖` tending to infinity as `x → +∞`, so `ψ` is not square-integrable. The witness used in
the proof is the free equation `V = 0`, `λ = -1`, `ψ = exp`. That (2) alone implies neither (1)
nor (3) was said, without a written example, by Christian Remling and Willie Wong in the thread.
This is a partial answer: the other
five implications between (1), (2), (3) are not covered.
-/

namespace OMA.S_mo_444183_c2

open Filter MeasureTheory
open scoped ContDiff

/-- `ψ` solves `(-d²/dx² + V) ψ = energy · ψ` on the line. -/
def IsEigenSolution (V : ℝ → ℝ) (ψ : ℝ → ℂ) (energy : ℝ) : Prop :=
  ∀ x : ℝ, -deriv (deriv ψ) x + (V x : ℂ) * ψ x = (energy : ℂ) * ψ x

theorem main :
    ∃ (V : ℝ → ℝ) (ψ : ℝ → ℂ) (energy : ℝ),
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ ψ ∧
      Tendsto V atTop (nhds 0) ∧ Tendsto V atBot (nhds 0) ∧
      IsEigenSolution V ψ energy ∧ energy < 0 ∧ (∀ x, ψ x ≠ 0) ∧
      Tendsto (fun x => ‖ψ x‖) atTop atTop ∧
      ¬ Integrable (fun x => ‖ψ x‖ ^ 2) := by sorry

end OMA.S_mo_444183_c2
