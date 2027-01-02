-- corrects: oeis-a385156
import Mathlib.Init

/-!
Complement symmetry of the graph restrictions, https://oeis.org/A385156
Credit: @pankajarm
Background for Jim Nastos and Clara Elliott's A385156. The admissibility
test on a simple graph is invariant under complementation, including
modular primeness and failure of splitness. An induced path is expressed
by a faithful labeling of its five vertices. No enumeration is claimed.
-/

namespace OMA.S_oeis_a385156_c2

abbrev Rel (V : Type) := V → V → Prop

def compl {V : Type} (G : Rel V) : Rel V := fun x y => x ≠ y ∧ ¬G x y

def primeGraph {V : Type} (G : Rel V) :=
  ∀ S : V → Prop, (∃ u v, S u ∧ S v ∧ u ≠ v) → (∃ x, ¬S x) →
    ¬(∀ w, ¬S w → ∀ u v, S u → S v → (G w u ↔ G w v))

def splitGraph {V : Type} (G : Rel V) :=
  ∃ S : V → Prop, ∀ x y, x ≠ y →
    (S x → S y → G x y) ∧ (¬S x → ¬S y → ¬G x y)

def avoids {V : Type} (G : Rel V) :=
  (∀ x y, G x y → ∃ z, G x z ∧ z ≠ y) ∧
  ¬∃ f : Fin 5 → V, (∀ i j, f i = f j → i = j) ∧
    ∀ i j, G (f i) (f j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val

def good {V : Type} (G : Rel V) :=
  primeGraph G ∧ ¬splitGraph G ∧ avoids G ∧ avoids (compl G)

theorem main : ∀ (V : Type) (G : Rel V), (∀ x, ¬G x x) →
    (∀ x y, G x y → G y x) →
    (∀ x, ¬compl G x x) ∧ (∀ x y, compl G x y → compl G y x) ∧
    (good G ↔ good (compl G)) := by sorry

end OMA.S_oeis_a385156_c2
