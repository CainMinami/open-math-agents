-- corrects: mo-369601
import Mathlib

/-!
MathOverflow 369601, Generalized Young symmetrizers, why not?

Block labels may be unused. Greediness is the Ferrers condition: the sets
of columns occupied by any two rows are nested. Ordering rows by inclusion
then makes each column an initial segment, hence gives the conjugate shape.

We answer the request for a distinguishing property X. The linear map
x ↦ R x C sends the span of the identity and all transpositions onto the
line through Y = R C exactly for Ferrers diagrams. This is the degree-one
part of the classical Young symmetrizer sandwich property.
-/
namespace OMA.S_mo_369601_c2

variable {n : ℕ}

def transverse (a b : Fin n → Fin n) : Prop :=
  ∀ i j, a i = a j → b i = b j → i = j

def greedy (a b : Fin n → Fin n) : Prop :=
  ∀ i j, (∃ k, a k = a i ∧ b k = b j) ∨ (∃ k, a k = a j ∧ b k = b i)

def blocks (a : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | ∀ i, a (g i) = a i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh i => (hg (h i)).trans (hh i)
  inv_mem' := fun {g} hg i => by simpa using (hg (g⁻¹ i)).symm

noncomputable section

abbrev Alg (n : ℕ) := MonoidAlgebra ℚ (Equiv.Perm (Fin n))

def basis (g : Equiv.Perm (Fin n)) : Alg n := MonoidAlgebra.single g 1

open Classical in
def rows (a : Fin n → Fin n) : Alg n :=
  ∑ g : blocks a, basis g.val

open Classical in
def cols (b : Fin n → Fin n) : Alg n :=
  ∑ g : blocks b, (Equiv.Perm.sign g.val : ℚ) • basis g.val

def young (a b : Fin n → Fin n) : Alg n := rows a * cols b

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → Fin n),
    transverse a b →
    young a b ≠ 0 ∧
    (greedy a b ↔ ∀ i j : Fin n, ∃ c : ℚ,
      rows a * basis (Equiv.swap i j) * cols b = c • young a b) := by sorry

end
end OMA.S_mo_369601_c2
