-- corrects: mo-40121
import Mathlib

namespace OMA.S_mo_40121_c2

/-!
The ambient objects are sets with membership E. Only the empty set and
the membership rule for s x = x ∪ {x} are needed. The von Neumann
naturals form the least class containing zero and closed under s.
Each property must come with its own induction argument. The other
properties are unavailable as hypotheses, even in the successor step.
-/

def Natural {V : Type} (zero : V) (s : V → V) (n : V) : Prop :=
  ∀ P : V → Prop, P zero → (∀ x, P x → P (s x)) → P n

def ByInduction {V : Type} (zero : V) (s : V → V) (goal : V → Prop) : Prop :=
  (∃ P : V → Prop, P zero ∧ (∀ x, P x → P (s x)) ∧ (∀ x, P x → goal x)) ∧
  (∀ n, Natural zero s n → goal n)

theorem main : ∀ (V : Type) (E : V → V → Prop) (zero : V) (s : V → V),
    (∀ a, ¬ E a zero) →
    (∀ a x, E a (s x) ↔ E a x ∨ a = x) →
    ByInduction zero s (fun n => ∀ a b, E a b → E b n → E a n) ∧
    ByInduction zero s (fun n => ¬ E n n) ∧
    ByInduction zero s (fun n => ∀ a, E a n → ¬ E n a) := by sorry

end OMA.S_mo_40121_c2
