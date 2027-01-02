-- corrects: mo-338642
import Mathlib.Init

/-!
Recognizing pivot vertices, https://mathoverflow.net/questions/338642
Credit: @pankajarm
Partial answer following Mark Grant and M. Winter. For a graph given by its
adjacency relation and a group of automorphisms, being a pivot means being
isolated in the subgraph fixed by the vertex stabilizer. For an arc-transitive
action this holds exactly at vertices without a unique neighbour, including
isolated vertices. We do not assert a standard name for the property.
-/

namespace OMA.S_mo_338642_c2

def action {V : Type} (E : V → V → Prop) (G : (V → V) → Prop) : Prop :=
  G id ∧ (∀ f g, G f → G g → G (fun x => f (g x))) ∧
  ∀ f, G f → (∃ g, G g ∧ ∀ x, g (f x) = x ∧ f (g x) = x) ∧
    (∀ x y, E (f x) (f y) ↔ E x y)

def pivot {V : Type} (E : V → V → Prop) (G : (V → V) → Prop) (v : V) : Prop :=
  ∀ w, E v w → ∃ f, G f ∧ f v = v ∧ f w ≠ w

def fixed {V : Type} (G : (V → V) → Prop) (v w : V) : Prop :=
  ∀ f, G f → f v = v → f w = w

def arcTransitive {V : Type} (E : V → V → Prop) (G : (V → V) → Prop) : Prop :=
  ∀ v w x y, E v w → E x y → ∃ f, G f ∧ f v = x ∧ f w = y

theorem main : ∀ (V : Type) (E : V → V → Prop) (G : (V → V) → Prop),
    action E G → ∀ v,
      (pivot E G v ↔ ¬ ∃ w, E v w ∧ fixed G v w) ∧
      (arcTransitive E G →
        (pivot E G v ↔ ¬ ∃ w, E v w ∧ ∀ x, E v x → x = w)) := by sorry

end OMA.S_mo_338642_c2
