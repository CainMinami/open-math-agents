-- corrects: mo-67270
import Mathlib

/-!
MathOverflow 67270. Group the last three coordinates together. First check
whether the stacked first column has a nonzero kernel. Otherwise restrict
the trailing matrix to the kernel of the first row and project its output
modulo the image of the stacked column. Test this induced map for a nonzero
kernel. Both steps use linear systems and need no block inverses.
-/
namespace OMA.S_mo_67270_c2
open Matrix

abbrev Block (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Tail (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

variable {k : Type} [Field k] {n : ℕ}

def topRow (A B C : Block k n) : Matrix (Fin n) (Tail n) k :=
  Matrix.of fun i => Sum.elim (A i) (Sum.elim (B i) (C i))

def leftCol (D G K : Block k n) : Matrix (Tail n) (Fin n) k :=
  Matrix.of (Sum.elim D (Sum.elim G K))

def trailing (E F H J L M : Block k n) : Matrix (Tail n) (Tail n) k :=
  fromBlocks 0 (Matrix.of fun i => Sum.elim (E i) (F i))
    (Matrix.of (Sum.elim H L)) (fromBlocks 0 J M 0)

def test (R : Matrix (Fin n) (Tail n) k) (S : Matrix (Tail n) (Fin n) k)
    (T : Matrix (Tail n) (Tail n) k) : Prop :=
  (∃ x, x ≠ 0 ∧ S.mulVec x = 0) ∨
  (∃ y, y ≠ 0 ∧ R.mulVec y = 0 ∧ T.mulVec y ∈ Set.range S.mulVec)

theorem main : ∀ (k : Type) [Field k] (n : ℕ), 0 < n →
    ∀ A B C E F J : Block k n,
    A.det = 0 → B.det = 0 → C.det = 0 → E.det = 0 → F.det = 0 → J.det = 0 →
    let R := topRow A B C
    (∀ D G H K L M : Block k n,
      D.det = 0 → G.det = 0 → H.det = 0 → K.det = 0 → L.det = 0 → M.det = 0 →
      let S := leftCol D G K
      let T := trailing E F H J L M
      (fromBlocks (0 : Block k n) R S T).det = 0 ↔ test R S T) ∧
    (let T := trailing E F Eᵀ J Fᵀ Jᵀ
     (fromBlocks (0 : Block k n) R (-Rᵀ) T).det = 0 ↔ test R (-Rᵀ) T) := by sorry

end OMA.S_mo_67270_c2
