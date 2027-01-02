-- corrects: mo-355818
import Mathlib

namespace OMA.S_mo_355818_c2

open Metric Set

/-- The homeomorphism identifies the open region with the open unit disk. -/
def OpenJordan {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ ∃ e : closure U ≃ₜ closedBall (0 : ℂ) 1,
    ∀ x : closure U, x.val ∈ U ↔ (e x).val ∈ ball (0 : ℂ) 1

/-- The essential question of https://mathoverflow.net/questions/355818.
We retain the full nested Jordan cover of Lemma 46B. B3 is pointwise
finiteness of the closures. The surface may also have boundary. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X],
    (Nonempty (ChartedSpace ℂ X) ∨ Nonempty (ChartedSpace {z : ℂ // 0 ≤ z.im} X)) →
    ∀ V W J : ℕ → Set X,
    (∀ n, OpenJordan (V n)) → (∀ n, OpenJordan (W n)) →
    (∀ n, ∃ U, OpenJordan U ∧ J n = closure U) →
    (∀ n, closure (V n) ⊆ W n) →
    (∀ x, ∃ n, x ∈ V n) →
    (∀ x, {n | x ∈ closure (W n)}.Finite) →
    (∀ n, V n ⊆ J n ∧ J n ⊆ W n) →
    (∀ x, ∃ n, x ∈ interior (J n)) →
    (∀ m n, m ≠ n → (frontier (J m) ∩ frontier (J n)).Finite) →
    ∀ n, {m | m ≠ n ∧ (J n ∩ J m).Nonempty}.Finite := by
  sorry

end OMA.S_mo_355818_c2
