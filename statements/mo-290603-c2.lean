-- corrects: mo-290603
import Mathlib

/-!
MathOverflow 290603. We ask for the group-algebra orthogonality in the
question, with one projector onto each basis line on the whole module.
The coefficient space on derangements identifies with their complex span
by extension by zero. The blocks of the basis must span irreducibles
inside the prescribed cycle-type summands.
Here IsConj expresses equality of cycle type in the symmetric group.
The coordinate formula follows already from orthogonal idempotents with
the specified line images: each fixes its own image and kills all others.
This concerns group-algebra projectors, not the usual Hermitian product.
-/
namespace OMA.S_mo_290603_c2
noncomputable section
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev D (n : ℕ) := {x : G n // ∀ a, x a ≠ a}
abbrev V (n : ℕ) := D n → ℂ
variable {n : ℕ}

def act (g : G n) (v : V n) : V n := fun x =>
  v ⟨g⁻¹ * x.val * g, by
    intro a h
    apply x.property (g a)
    simpa using congrArg g h⟩

def applyAlg (e : MonoidAlgebra ℂ (G n)) (v : V n) : V n :=
  fun x => ∑ g : G n, e.coeff g * act g v x

def stable (W : Submodule ℂ (V n)) : Prop :=
  ∀ g : G n, ∀ v ∈ W, act g v ∈ W

def irreducibleBlock (W : Submodule ℂ (V n)) : Prop :=
  W ≠ ⊥ ∧ stable W ∧
  (∃ d : D n, ∀ v ∈ W, ∀ x : D n, ¬ IsConj x.val d.val → v x = 0) ∧
  ∀ U : Submodule ℂ (V n), U ≤ W → stable U → U = ⊥ ∨ U = W

theorem main : ∀ n : ℕ, ∃ (ι κ : Type) (b : Module.Basis ι ℂ (V n))
    (block : ι → κ) (e : ι → MonoidAlgebra ℂ (G n)),
    (∀ k, irreducibleBlock (Submodule.span ℂ (b '' {i | block i = k}))) ∧
    ((∀ i, e i * e i = e i) ∧ (∀ i j, i ≠ j → e i * e j = 0)) ∧
    (∀ i (v : V n), applyAlg (e i) v = b.repr v i • b i) := by
  sorry

end
end OMA.S_mo_290603_c2
