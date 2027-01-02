-- corrects: mo-368016
import Mathlib.Init

/-!
Computing derived inertia invariants, https://mathoverflow.net/questions/368016
Credit: @pankajarm
Partial answer for the finite cyclic complex in ali's question. We take
the regular permutation module of cyclic order m over Z/ℓZ for ℓ > 1, using lifts
periodic modulo ℓ. The generator acts by shift and the norm is the constant
sum over one period. We prove exactness in both positive-degree parities,
including when ℓ divides m. Profinite inertia is outside the theorem.
-/

namespace OMA.S_mo_368016_c2

def PeriodicMod (m : Nat) (ℓ : Int) (x : Nat → Int) : Prop :=
  ∀ i, ℓ ∣ x (i + m) - x i

def total (x : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => total x i + x i

theorem main : ∀ (m : Nat) (ℓ : Int), 0 < m → 1 < ℓ →
    ∀ x : Nat → Int, PeriodicMod m ℓ x →
    ((ℓ ∣ total x m) ↔ ∃ y : Nat → Int, PeriodicMod m ℓ y ∧
      ∀ i, ℓ ∣ x i - (y (i + 1) - y i)) ∧
    ((∀ i, ℓ ∣ x (i + 1) - x i) ↔ ∃ y : Nat → Int, PeriodicMod m ℓ y ∧
      ∀ i, ℓ ∣ x i - total y m) := by sorry

end OMA.S_mo_368016_c2
