-- corrects: mo-484782
import Mathlib

/-!
MathOverflow 484782, question 1. Stanley, Smith normal form in combinatorics,
Conjecture 7.4, with the integral polytabloid lattice.
Cells and entries are numbered from zero. A permutation sends a cell to its entry.
The two integral changes of basis put the operator in diagonal form, largest
factor first (the sets of cells decrease, hence the reverse divisibility chain).
Signs are absorbed into the bases.
-/
namespace OMA.S_mo_484782_c2
open Equiv
variable {n : ℕ}

def Shape (r c : Fin n → Fin n) : Prop :=
  (∀ i j, r i = r j → c i = c j → i = j) ∧
  ∀ i a b, a ≤ r i → b ≤ c i → ∃ j, r j = a ∧ c j = b

def tableaux (r c : Fin n → Fin n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun t => ∀ i j, r i ≤ r j → c i ≤ c j → t i ≤ t j

def factor (r c : Fin n → Fin n) (k : Fin n) (d : ℕ) : ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i =>
    d < ((tableaux r c).filter fun t => t i = k).card), ((c i : ℤ) - r i)

-- A tabloid records the row of each entry.
abbrev Ambient (n : ℕ) := (Fin n → Fin n) → ℤ

def act (g : Perm (Fin n)) (v : Ambient n) : Ambient n :=
  fun u => v (u ∘ g)

def polytabloid (r c : Fin n → Fin n) : Ambient n :=
  ∑ g ∈ Finset.univ.filter (fun g : Perm (Fin n) => c ∘ g = c),
    act g (fun u => if u = r then (Perm.sign g : ℤ) else 0)

-- The smallest invariant integral submodule containing the initial polytabloid.
def specht (r c : Fin n → Fin n) : Submodule ℤ (Ambient n) :=
  sInf {U : Submodule ℤ (Ambient n) | polytabloid r c ∈ U ∧
    ∀ g v, v ∈ U → act g v ∈ U}

def jm (k : Fin n) (v : Ambient n) : Ambient n :=
  ∑ i ∈ Finset.Iio k, act (swap i k) v

abbrev Coordinates (r c : Fin n → Fin n) := Fin (tableaux r c).card → ℤ

theorem main : ∀ (n : ℕ) (r c : Fin n → Fin n), Shape r c → ∀ k : Fin n,
    ∃ A B : Coordinates r c ≃ₗ[ℤ] specht r c, ∀ x,
      jm k (A x).val = (B (fun i => factor r c k i.val * x i)).val := by
  sorry

end OMA.S_mo_484782_c2
