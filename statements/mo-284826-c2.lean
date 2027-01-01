-- corrects: mo-284826
import Mathlib

/-!
MathOverflow 284826. Work in an arbitrary complex star algebra, including
bounded operators on any complex Hilbert space. No commutation is assumed.
Group the last two summands together. Away from zero use a Schur complement.
At zero a left inverse of the first column supplies a row operation creating
an identity pivot. Both criteria test only two-by-two operator matrices.
-/
namespace OMA.S_mo_284826_c2
open Matrix

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

def col (A B : R) : Matrix (Fin 2) (Fin 1) R := !![A; B]

def tailBlock (C : R) : Matrix (Fin 2) (Fin 2) R := !![0, star C; C, 0]

def three (A B C : R) :=
  fromBlocks 0 (col A B)ᴴ (col A B) (tailBlock C)

theorem main :
    ∀ (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] (A B C : R),
    let V := col A B
    let T := tailBlock C
    (∀ z : ℂ, z ≠ 0 → (z ∈ spectrum ℂ (three A B C) ↔
      z ∈ spectrum ℂ (T + V * (z⁻¹ • Vᴴ)))) ∧
    ((0 : ℂ) ∉ spectrum ℂ (three A B C) ↔
      ∃ X : Matrix (Fin 1) (Fin 2) R, X * V = 1 ∧
        IsUnit (T - V * (Vᴴ + X * T))) := by sorry

end OMA.S_mo_284826_c2
