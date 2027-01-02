-- corrects: mo-48770
import Mathlib

/-!
Tom LaGatta, https://mathoverflow.net/questions/48770
The discussion and the asker's follow-up identify this as an elementary exercise.
This is a formalization of that exercise, with no claim of resolving an open problem.

For a nonnegative bound, the two inequalities below express exactly the bound on
the maximum of the uniform norm and the Lipschitz constant. This formulation also
handles empty sets and continuous functions whose Lipschitz constant is infinite.
We spell out convergence on every compact set since these quantities need not be
finite seminorms on the whole space of continuous functions.
-/

open Filter Topology Metric

namespace OMA.S_mo_48770_c2

def BoundedOn {X : Type} [MetricSpace X] (K : Set X) (g : X → ℝ) (b : ℝ) : Prop :=
  (∀ x ∈ K, |g x| ≤ b) ∧
  (∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ b * dist x y)

theorem main : ∀ (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (Dseq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ), 0 ≤ h → IsCompact D → (∀ n, IsCompact (Dseq n)) →
    (∀ n, Continuous (F n)) → Continuous f →
    Tendsto (fun n ↦ hausdorffEDist (Dseq n) D) atTop (𝓝 0) →
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, BoundedOn K (fun x ↦ F n x - f x) ε) →
    (∀ n, BoundedOn (Dseq n) (F n) h) → BoundedOn D f h := by sorry

end OMA.S_mo_48770_c2
