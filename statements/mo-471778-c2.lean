-- corrects: mo-471778
import Mathlib

/-!
MathOverflow 471778, https://mathoverflow.net/questions/471778

The field interface matters. With field operations, equality and an enumeration
(repetitions allowed), run successive trials from index zero until one returns
a pair. The displayed generator images then specify the entire isomorphism
by linearity and multiplication. Splitting is a promise, never an input map.

Without a field presentation, consider the pure field model with constants
0, 1, inputs a, b, arithmetic, inversion and equality branches. Every register
stays in every subfield containing the inputs, regardless of branching or
running time. The second conjunct gives a split instance where even the two
generator images cannot have all entries in such a subfield. Thus additional
access to field elements is essential for a general algorithm in this model.
-/

namespace OMA.S_mo_471778_c2

def trial {F : Type} [Field F] [DecidableEq F] (a b : F) (enum : ℕ → F)
    (n : ℕ) : Option (F × F) :=
  let p := enum n.unpair.1
  let r := enum n.unpair.2
  if p ^ 2 - a * r ^ 2 = b then some (p, r) else none

theorem main :
    (∀ (F : Type) [Field F] [DecidableEq F] (a b : F),
      (2 : F) ≠ 0 → a ≠ 0 → b ≠ 0 →
      ∀ enum : ℕ → F, Function.Surjective enum →
      (Nonempty (QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) →
        ∃ n, trial a b enum n ≠ none) ∧
      (∀ n p r, trial a b enum n = some (p, r) →
        ∃ e : QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
          e ⟨0, 1, 0, 0⟩ = !![0, a; 1, 0] ∧
          e ⟨0, 0, 1, 0⟩ = !![p, -(a * r); r, -p])) ∧
    (∃ (F : Type) (inst : Field F) (a b : F) (S : Subfield F),
      (2 : F) ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ∈ S ∧ b ∈ S ∧
      Nonempty (QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ∧
      ∀ e : QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F,
        ¬ (∀ i j, e ⟨0, 1, 0, 0⟩ i j ∈ S ∧ e ⟨0, 0, 1, 0⟩ i j ∈ S)) := by sorry

end OMA.S_mo_471778_c2
