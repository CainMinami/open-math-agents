-- corrects: mo-342501
import Mathlib

/-!
A geometric characterization for both questions in https://mathoverflow.net/questions/342501.
For each closed subspace with quotient isomorphic to F, look for a set A meeting
every coset. Differences of points in A must stay uniformly away from the subspace
at each positive scale, or at a fixed positive angle in the Lipschitz case.
The criteria use only subspaces, sets and norm inequalities in E.
-/
namespace OMA.S_mo_342501_c2

variable {𝕜 E : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def Covers (K : Submodule 𝕜 E) (A : Set E) : Prop :=
  ∀ x : E, ∃ a ∈ A, x - a ∈ K

def SeparatedAtScales (K : Submodule 𝕜 E) : Prop :=
  ∃ A : Set E, Covers K A ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ k ∈ K, ‖a - b - k‖ < δ → dist a b < ε

def Angled (K : Submodule 𝕜 E) : Prop :=
  ∃ A : Set E, Covers K A ∧ ∃ C : ℝ, 0 < C ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ k ∈ K, dist a b ≤ C * ‖a - b - k‖

theorem main : ∀ (𝕜 E F : Type) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    ((∀ f : E →L[𝕜] F, Function.Surjective f →
      ∃ g : F → E, Function.RightInverse g f ∧ UniformContinuous g) ↔
     ∀ K : Submodule 𝕜 E, IsClosed (K : Set E) →
       Nonempty ((E ⧸ K) ≃L[𝕜] F) → SeparatedAtScales K) ∧
    ((∀ f : E →L[𝕜] F, Function.Surjective f →
      ∃ g : F → E, Function.RightInverse g f ∧ ∃ L, LipschitzWith L g) ↔
     ∀ K : Submodule 𝕜 E, IsClosed (K : Set E) →
       Nonempty ((E ⧸ K) ≃L[𝕜] F) → Angled K) := by sorry

end OMA.S_mo_342501_c2
