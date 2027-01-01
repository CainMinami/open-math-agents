-- corrects: mo-40866
import Mathlib

/-!
Finding generalised Lyndon words (MathOverflow 40866, algorithm question).
Bool represents a letter and its formal inverse, ordered false < true.
The free group on three generators has the finite presentation with no relations.
Even for one fixed action with primitive recursive generators and inverses,
and with First defined everywhere, no algorithm works on all infinite orbits.
-/
namespace OMA.S_mo_40866_c2

abbrev Word := List Bool
abbrev Action := FreeGroup (Fin 3) →* Equiv.Perm Word

def orbit (ρ : Action) (w : Word) : Set Word :=
  Set.range fun g => ρ g w

def IsFirst (ρ : Action) (w u : Word) : Prop :=
  IsLeast (orbit ρ w) u

theorem main :
    ∃ ρ : Action,
      (∀ i : Fin 3, Primrec (fun w => ρ (FreeGroup.of i) w) ∧
        Primrec (fun w => ρ (FreeGroup.of i)⁻¹ w)) ∧
      (∀ w, ∃ u, IsFirst ρ w u) ∧
      (∃ w, (orbit ρ w).Infinite) ∧
      ¬ ∃ f : Word → Word, Computable f ∧
        ∀ w, (orbit ρ w).Infinite → IsFirst ρ w (f w) := by sorry

end OMA.S_mo_40866_c2
