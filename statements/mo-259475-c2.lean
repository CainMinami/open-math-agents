-- corrects: mo-259475
import Mathlib

/-!
MathOverflow 259475. Index zero denotes the first sample. The integral excludes
the current error and the derivative uses the proposed forward displacement.
We give a sufficient tuning for a family with an arbitrary unit constraint
normal, and a separate necessary limit condition for general smooth data.
-/
namespace OMA.S_mo_259475_c2
open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def PID (F : E → E) (g : E → ℝ) (G : E → E) (α p i d : ℝ)
    (x : ℕ → E) (μ : ℕ → ℝ) : Prop :=
  ∀ n, x (n+1) = x n - α • (F (x n) + μ n • G (x n)) ∧
    μ (n+1) = p * g (x n) + i * (∑ k ∈ Finset.range n, g (x k)) +
      d * ⟪G (x n), x (n+1) - x n⟫

def Grad (f : E → ℝ) (F : E → E) : Prop :=
  ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    (∀ (f g : E → ℝ) (F G : E → E), ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ g →
      Grad f F → Grad g G → Continuous F → Continuous G →
      ∀ (α p i d : ℝ), 0 < α → i ≠ 0 → ∀ (x : ℕ → E) (μ : ℕ → ℝ) (z : E) (m : ℝ),
      PID F g G α p i d x μ → Tendsto x atTop (𝓝 z) → Tendsto μ atTop (𝓝 m) →
      g z = 0 ∧ F z + m • G z = 0) ∧
    (∀ (u : E), ‖u‖ = 1 → ∀ (c b α : ℝ), 0 < c → 0 < α → α*c < 1 →
      let f := fun y : E => c / 2 * ‖y‖ ^ 2 + b * ⟪u, y⟫
      let g := fun y : E => ⟪u, y⟫
      let F := fun y : E => c • y + b • u
      let G := fun _ : E => u
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧ Grad f F ∧ Grad g G ∧
      g 0 = 0 ∧ (∀ y, g y = 0 → y ≠ 0 → f 0 < f y) ∧
      ∃ p i d : ℝ, 0 < p ∧ 0 < i ∧ 0 < d ∧
        ∀ (y : E) (v : ℝ), ∃ (x : ℕ → E) (μ : ℕ → ℝ),
          x 0 = y ∧ μ 0 = v ∧ PID F g G α p i d x μ ∧
          (∀ n : ℕ, g (x (n+3)) = 0 ∧ μ (n+3) = -b) ∧
          Tendsto x atTop (𝓝 0) ∧ Tendsto μ atTop (𝓝 (-b))) := by sorry

end OMA.S_mo_259475_c2
