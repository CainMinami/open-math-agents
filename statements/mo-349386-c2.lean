-- corrects: mo-349386
import Mathlib

/-!
For each output order k, count simple contraction types by fixed labelled
graphs, and copies of each labelled target up to equality of the vertex
partition. Connected blocks can be contracted along spanning trees.
Summing the type counts for k from 1 through 2^n gives the full count.
Source https://mathoverflow.net/questions/349386
-/
namespace OMA.S_mo_349386_c2

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Graph (k : ℕ) := Fin k → Fin k → Prop
abbrev Perm (k : ℕ) := Equiv.Perm (Fin k)

variable {n k : ℕ}

def edge (x y : Cube n) : Prop := ∃! i, x i ≠ y i

def valid (f : Cube n → Fin k) : Prop :=
  Function.Surjective f ∧ ∀ x y, f x = f y →
    Relation.ReflTransGen (fun u v => edge u v ∧ f u = f v) x y

def output (f : Cube n → Fin k) : Graph k :=
  fun i j => i ≠ j ∧ ∃ x y, edge x y ∧ f x = i ∧ f y = j

def rename (p : Perm k) (H : Graph k) : Graph k :=
  fun i j => H (p.symm i) (p.symm j)

abbrev Targets (n k : ℕ) :=
  { H : Graph k // ∃ f : Cube n → Fin k, valid f ∧ output f = H }

abbrev Models (n : ℕ) (H : Graph k) :=
  { f : Cube n → Fin k // valid f ∧ output f = H }

def partitionOf {H : Graph k} (f : Models n H) :=
  fun x y => f.val x = f.val y

def iso (n k : ℕ) : Setoid (Targets n k) where
  r A B := ∃ p : Perm k, rename p B.val = A.val
  iseqv := by
    constructor
    · exact fun A => ⟨1, rfl⟩
    · rintro A B ⟨p,h⟩
      refine ⟨p.symm, ?_⟩
      rw [← h]
      funext i j
      simp [rename]
    · rintro A B C ⟨p,h⟩ ⟨q,e⟩
      exact ⟨p*q, by rw [← h, ← e]; rfl⟩

theorem main : ∀ n k : ℕ,
    Nat.card (Quotient (iso n k)) * k.factorial =
      ∑ p : Perm k, Nat.card { H : Targets n k // rename p H.val = H.val } ∧
    ∀ H : Graph k,
      Nat.card (Set.range (partitionOf (n := n) (H := H))) *
        Nat.card { p : Perm k // rename p H = H } =
      Nat.card (Models n H) := by sorry

end OMA.S_mo_349386_c2
