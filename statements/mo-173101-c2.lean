-- corrects: mo-173101
import Mathlib

/-!
MathOverflow 173101 (Arash). A sufficient geometric condition for bounded regions.
For each probe point, decisions within a given distance form a convex set,
as do adversary parameters keeping the region at least a given distance away.
The interchange holds simultaneously for every closed offset and the regions
themselves. Compact nonempty values ensure zero distance detects membership.
-/
namespace OMA.S_mo_173101_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ (m n d : ℕ) (X : Set (Space m)) (Y : Set (Space n))
      (R : Space m → Space n → Set (Space d)),
      X.Nonempty → Convex ℝ X → IsCompact X →
      Y.Nonempty → Convex ℝ Y → IsCompact Y →
      (∀ x ∈ X, ∀ y ∈ Y, (R x y).Nonempty ∧ IsCompact (R x y)) →
      (∀ z, ∀ y ∈ Y, LowerSemicontinuousOn (fun x => Metric.infDist z (R x y)) X) →
      (∀ z, ∀ x ∈ X, UpperSemicontinuousOn (fun y => Metric.infDist z (R x y)) Y) →
      (∀ z r, ∀ y ∈ Y, Convex ℝ {x ∈ X | Metric.infDist z (R x y) ≤ r}) →
      (∀ z r, ∀ x ∈ X, Convex ℝ {y ∈ Y | r ≤ Metric.infDist z (R x y)}) →
      (∀ r : ℝ, 0 ≤ r →
        (⋃ x ∈ X, ⋂ y ∈ Y, {z | Metric.infDist z (R x y) ≤ r}) =
        (⋂ y ∈ Y, ⋃ x ∈ X, {z | Metric.infDist z (R x y) ≤ r})) ∧
      (⋃ x ∈ X, ⋂ y ∈ Y, R x y) = (⋂ y ∈ Y, ⋃ x ∈ X, R x y) := by sorry

end OMA.S_mo_173101_c2
