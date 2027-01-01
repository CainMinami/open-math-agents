-- corrects: mo-228710
import Mathlib

/-!
MathOverflow 228710. The two blocks are represented by a disjoint sum.
We count ordered pairs by inclusion-exclusion on invariant subsets.
For a proposed family of invariant subsets, their membership profiles
must separate the marked points and assign each point to one marked point.
The permanent counts matchings satisfying all prescribed invariances.
-/
namespace OMA.S_mo_228710_c2
open Equiv Finset
open scoped Classical
noncomputable section

abbrev Points (n m : ℕ) := Fin n ⊕ Fin m
variable {n m : ℕ}

def Placed (p : Perm (Points n m)) : Prop :=
  ∀ x, ∃! i : Fin n, p.SameCycle x (.inl i)

/-- A tag of true refers to the left factor, false to the right. -/
abbrev Cut (n m : ℕ) := Bool × Finset (Points n m)

def Valid (F : Finset (Cut n m)) : Prop :=
  ∀ b : Bool, ∀ x : Points n m, ∃! i : Fin n,
    ∀ S, (b, S) ∈ F → (x ∈ S ↔ Sum.inl i ∈ S)

/-- An edge x → y of the right factor forces y → p x on the left. -/
def Edge (p : Perm (Points n m)) (c : Cut n m) (x y : Points n m) : Prop :=
  if c.1 then (y ∈ c.2 ↔ p x ∈ c.2) else (x ∈ c.2 ↔ y ∈ c.2)

def matching (p : Perm (Points n m)) (F : Finset (Cut n m)) :
    Matrix (Points n m) (Points n m) ℤ :=
  Matrix.of fun y x => if ∀ c ∈ F, Edge p c x y then 1 else 0

theorem main : ∀ {n m : ℕ} (a : Perm (Fin n)) (b : Perm (Fin m)),
    let p : Perm (Points n m) := Equiv.sumCongr a b
    ((univ.filter fun t : Perm (Points n m) × Perm (Points n m) =>
      t.1 * t.2 = p ∧ Placed t.1 ∧ Placed t.2).card : ℤ) =
    ∑ F ∈ univ.filter (Valid (n := n) (m := m)),
      ∑ T ∈ (univ \ F).powerset, (-1 : ℤ) ^ T.card *
        (matching p (F ∪ T)).permanent := by sorry

end
end OMA.S_mo_228710_c2
