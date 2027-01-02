-- corrects: mo-177396
import Mathlib

/-!
An exact geometric description for https://mathoverflow.net/questions/177396.
In each degree take the closed real convex hull of the monomial vectors of
the cube multiplied by scalars in the complex unit disk. Intersect the
inverse images of these hulls. The left side expresses the supremum bound
using every nonnegative upper bound on the cube.
-/
namespace OMA.S_mo_177396_c2
open MvPolynomial

def cube (d : ℕ) : Set (Fin d → ℂ) :=
  {x | ∀ i, ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ x i = t}

def liftVec {d : ℕ} (s : Finset (Fin d →₀ ℕ)) (x : Fin d → ℂ) : s → ℂ :=
  fun a => a.val.prod fun i k => x i ^ k

def body {d : ℕ} (s : Finset (Fin d →₀ ℕ)) : Set (s → ℂ) :=
  closure (convexHull ℝ {v | ∃ x ∈ cube d, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ v = u • liftVec s x})

theorem main : ∀ (d : ℕ) (z : Fin d → ℂ),
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (p : MvPolynomial (Fin d) ℂ), p.IsHomogeneous n →
      ∀ B : ℝ, 0 ≤ B → (∀ x ∈ cube d, ‖eval x p‖ ≤ B) → ‖eval z p‖ ≤ K * B) ↔
    ∀ (n : ℕ) (s : Finset (Fin d →₀ ℕ)), (∀ a ∈ s, a.degree = n) →
      liftVec s z ∈ body s := by sorry

end OMA.S_mo_177396_c2
