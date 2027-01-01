-- corrects: mo-426045
import Mathlib

/-!
A boundary criterion for the question of AB_IM, https://mathoverflow.net/questions/426045.
The distance is constant on the frontier (its value is unspecified).
Positive interior peaks and exterior local minima are excluded.
For example, in a compact interval take two disjoint equal closed intervals
strictly inside it as Y and their midpoints as K.
-/
namespace OMA.S_mo_426045_c2
open Metric Set

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (K Y : Set X),
    K.Nonempty → K.Nontrivial → IsClosed K → K ⊆ Y →
    let D := fun x : X => infDist x K
    let r := sSup (D '' Y)
    0 < r →
    (∀ a ∈ frontier Y, ∀ b ∈ frontier Y, D a = D b) →
    (∀ x ∈ interior Y, 0 < D x → ¬ IsLocalMax D x) →
    (∀ x ∉ closure Y, ¬ IsLocalMin D x) →
    ∀ f : X → ℝ, LowerSemicontinuous f → (∀ x, 0 ≤ f x) →
    (∃ δ : ℝ, δ < r / 2 ∧ ∀ x, |f x - D x| ≤ δ) →
    {x | f x ≤ r / 2}.Nonempty → {x | f x ≤ r / 2} ⊆ Y := by sorry

end OMA.S_mo_426045_c2
