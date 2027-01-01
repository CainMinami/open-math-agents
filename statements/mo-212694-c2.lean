-- corrects: mo-212694
import Mathlib

/-!
# Phase facts as maximal cliques
https://mathoverflow.net/questions/212694

Use two copies of the monoid, for points and tests. Even a point tested
against itself now uses two distinct tokens. Each fact inherits a space
on its points and all tests, with the same relation on overlaps.
Globally the maximal cliques represent exactly the facts. The clique
criterion for multiplying points against tests realizes tensor residuation.
This is a representation of phase semantics, not an identification of
phase tensor with the categorical tensor of coherence spaces.
-/
namespace OMA.S_mo_212694_c2

variable {M : Type} [CommMonoid M]

def perp (P A : Set M) : Set M := {x | ∀ y ∈ A, x * y ∈ P}

def Fact (P : Set M) := {A : Set M // perp P (perp P A) = A}

def block (A B : Set M) : Set (Bool × M) :=
  {u | if u.1 then u.2 ∈ B else u.2 ∈ A}

def points (K : Set (Bool × M)) : Set M := {x | (false, x) ∈ K}

def tests (K : Set (Bool × M)) : Set M := {x | (true, x) ∈ K}

def coherent (P : Set M) (u v : Bool × M) : Prop :=
  u.1 = v.1 ∨ u.2 * v.2 ∈ P

def Clique (P : Set M) (K : Set (Bool × M)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, coherent P u v

def MaxClique (P : Set M) :=
  {K : Set (Bool × M) // Clique P K ∧ ∀ L, K ⊆ L → Clique P L → L ⊆ K}

def products (A B : Set M) : Set M := {z | ∃ x ∈ A, ∃ y ∈ B, x * y = z}

def tensor (P A B : Set M) := perp P (perp P (products A B))

def lolli (A C : Set M) : Set M := {y | ∀ x ∈ A, x * y ∈ C}

theorem main : ∀ (M : Type) [CommMonoid M] (P : Set M),
    (∀ u, coherent P u u) ∧
    (∀ u v, coherent P u v → coherent P v u) ∧
    ∃ e : Fact P ≃ MaxClique P,
      (∀ A, (e A).val = block A.val (perp P A.val)) ∧
      ∀ A B C : Fact P,
        perp P (perp P (lolli A.val C.val)) = lolli A.val C.val ∧
        (tensor P A.val B.val ⊆ C.val ↔
          Clique P (block (products (points (e A).val) (points (e B).val))
            (tests (e C).val))) ∧
        (tensor P A.val B.val ⊆ C.val ↔ B.val ⊆ lolli A.val C.val) := by sorry

end OMA.S_mo_212694_c2
