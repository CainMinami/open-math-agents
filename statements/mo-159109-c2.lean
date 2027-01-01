-- corrects: mo-159109
import Mathlib

/-!
MathOverflow 159109.  A C¹ autonomous field with a global integral curve through
every point defines a unique two-sided flow by ODE uniqueness. We quantify over
those curves directly. The Lyapunov function decreases strictly off equilibria.
The two vectors encode the real and imaginary parts of an eigenvector.
-/
namespace OMA.S_mo_159109_c2
open MeasureTheory Filter Topology

abbrev State (n : ℕ) := Fin n → ℝ

def Orbit {n : ℕ} (f : State n → State n) (x : State n) (γ : ℝ → State n) : Prop :=
  γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t

def Unstable {n : ℕ} (f : State n → State n) (p : State n) : Prop :=
  f p = 0 ∧ ∃ (a b : ℝ) (v w : State n), 0 < a ∧ (v ≠ 0 ∨ w ≠ 0) ∧
    fderiv ℝ f p v = a • v - b • w ∧ fderiv ℝ f p w = b • v + a • w

theorem main : ∀ (n : ℕ) (f : State n → State n), ContDiff ℝ 1 f →
    (∀ x, ∃ γ, Orbit f x γ) →
    (∃ V : State n → ℝ, Differentiable ℝ V ∧
      ∀ x, f x ≠ 0 → fderiv ℝ V x (f x) < 0) →
    volume {x : State n | ∃ γ p, Orbit f x γ ∧ Unstable f p ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (γ ∘ t) atTop (𝓝 p)} = 0 := by
  sorry

end OMA.S_mo_159109_c2
