-- corrects: mse-3145465
import Mathlib

/-!
Math Stack Exchange 3145465. A node (S,x) denotes the conjunction fixing
each variable in S to its value in x. The input predicate lists the terms
of the DNF, ignoring values outside S. Marked is the least closure under
extension and merging both polarities, within levels three through six.
-/
namespace OMA.S_mse_3145465_c2

inductive Marked {V : Type} [DecidableEq V]
    (D : Finset V → (V → Bool) → Prop) : Finset V → (V → Bool) → Prop
  | input {S x} : D S x → Marked D S x
  | child {S x y i} : Marked D S x → S.card < 6 → i ∉ S →
      (∀ j ∈ S, x j = y j) → Marked D (insert i S) y
  | merge {S : Finset V} {x : V → Bool} {i : V} :
      3 ≤ S.card → S.card < 6 → i ∉ S →
      (∀ b : Bool, Marked D (insert i S) (Function.update x i b)) → Marked D S x

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ D : Finset V → (V → Bool) → Prop,
    (∀ S x, D S x → S.card = 3) →
    (∀ S x y, D S x → (∀ j ∈ S, x j = y j) → D S y) →
    ((∀ S : Finset V, S.card = 3 → ∀ x, Marked D S x) ↔
      ∀ x, ∃ S, D S x) := by sorry

end OMA.S_mse_3145465_c2
