-- corrects: mo-375068
import Mathlib.Init

/-!
Existence of stable spaces, https://mathoverflow.net/questions/375068
Credit: @pankajarm
A product absorption criterion. If X splits as Z × Y, its countable power
absorbs Y. We construct mutually inverse maps and prove that the forward
bijection preserves and reflects sequential convergence, using coordinatewise
convergence on products. For metrizable spaces this gives a homeomorphism.
The theorem uses abstract convergence relations and does not establish a
universal factorization for almost zero-dimensional Fσδ spaces.
-/

namespace OMA.S_mo_375068_c2

abbrev Conv (A : Type) := (Nat → A) → A → Prop

def prodConv {A B : Type} (c : Conv A) (d : Conv B) : Conv (A × B) :=
  fun f x => c (fun n => (f n).1) x.1 ∧ d (fun n => (f n).2) x.2

def powerConv {A : Type} (c : Conv A) : Conv (Nat → A) :=
  fun f x => ∀ k, c (fun n => f n k) (x k)

theorem main : ∀ (X Y Z : Type) (cx : Conv X) (cy : Conv Y) (cz : Conv Z)
    (split : X → Z × Y) (join : Z × Y → X),
    (∀ x, join (split x) = x) → (∀ p, split (join p) = p) →
    (∀ s x, cx s x ↔ prodConv cz cy (fun n => split (s n)) (split x)) →
    ∃ (f : (Nat → X) × Y → Nat → X) (g : (Nat → X) → (Nat → X) × Y),
      (∀ p, g (f p) = p) ∧ (∀ x, f (g x) = x) ∧
      (∀ s p, prodConv (powerConv cx) cy s p ↔
        powerConv cx (fun n => f (s n)) (f p)) := by sorry

end OMA.S_mo_375068_c2
