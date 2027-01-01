-- corrects: mo-428067
import Mathlib

/-!
MathOverflow 428067. The set Pow(a) is the closed neighbourhood of a
in the undirected power graph. Count it from the cyclic subgroup lattice
of any finite group, and purely from the two orders in the cyclic case.
-/
namespace OMA.S_mo_428067_c2

open Subgroup

def powerNeighbors {G : Type} [Group G] (a : G) : Set G :=
  {b | b ∈ zpowers a ∨ a ∈ zpowers b}

noncomputable def comparableCyclic {G : Type} [Group G] [Finite G] (a : G) :
    Finset (Subgroup G) := by
  classical
  exact ({H : Subgroup G | IsCyclic H ∧ (H ≤ zpowers a ∨ zpowers a ≤ H)} : Set (Subgroup G)).toFinite.toFinset

theorem main : ∀ (G : Type) [Group G] [Finite G] (a : G),
    (powerNeighbors a).ncard =
      ∑ H ∈ comparableCyclic a, Nat.totient (Nat.card H) ∧
    (IsCyclic G → (powerNeighbors a).ncard =
      ∑ d ∈ (Nat.card G).divisors with d ∣ orderOf a ∨ orderOf a ∣ d,
        Nat.totient d) := by sorry

end OMA.S_mo_428067_c2
