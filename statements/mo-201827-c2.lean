-- corrects: mo-201827
import Mathlib

/-!
https://mathoverflow.net/questions/201827
One general class is obtained by gluing arbitrary polytopes along a common
exposed face in opposite closed half-spaces. The input lists need not be
irredundant. With at most k generators each, all three vertex counts are
at most k, and the intersection has the sharper bound given by the common
face generators. The dimension and the linear functional are arbitrary.
-/
namespace OMA.S_mo_201827_c2

theorem main : ∀ (n : ℕ) (A B C : Finset (Fin n → ℝ))
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (t : ℝ),
    C ⊆ A → C ⊆ B →
    (∀ x ∈ C, f x = t) →
    (∀ x ∈ A, x ∉ C → f x < t) →
    (∀ x ∈ B, x ∉ C → t < f x) →
    let P := convexHull ℝ (A : Set (Fin n → ℝ))
    let Q := convexHull ℝ (B : Set (Fin n → ℝ))
    P ∩ Q = convexHull ℝ (C : Set (Fin n → ℝ)) ∧
    (P.extremePoints ℝ).encard ≤ A.card ∧
    (Q.extremePoints ℝ).encard ≤ B.card ∧
    ((P ∩ Q).extremePoints ℝ).encard ≤ C.card := by
  sorry

end OMA.S_mo_201827_c2
