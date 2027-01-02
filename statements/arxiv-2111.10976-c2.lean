-- corrects: arxiv-2111.10976
import Mathlib

/-!
Rational linear subspaces of hypersurfaces over finite fields, https://arxiv.org/abs/2111.10976
(M. I. de Frutos Fernández, S. Garai, K. Isham, T. Murayama, G. Smith)

Question. "It remains an open question whether smooth cubic threefolds over F_7, F_8, and F_9
always contain a rational line."

Partial answer. `main` proves that the answer is yes for two families of cubic threefolds:
1. every smooth diagonal cubic threefold a₀x₀³ + ... + a₄x₄³ = 0 over a field with 7
   elements contains a rational line;
2. every smooth diagonal cubic threefold over a field with 8 elements contains a rational line;
3. over a field with 9 elements (where no diagonal cubic is smooth) every cyclic cubic threefold
   a₀x₀²x₁ + a₁x₁²x₂ + a₂x₂²x₃ + a₃x₃²x₄ + a₄x₄²x₀ = 0 with all aᵢ nonzero is smooth and contains
   a rational line.
Smooth cubic threefolds outside these families are not treated; the question stays open for them.

Model. A threefold is its equation, a polynomial in five variables. Smooth means that the equation
and its five partial derivatives have no common zero except 0 over the algebraic closure. A rational
line is given by two linearly independent vectors p, q over the ground field such that substituting
S p + T q into the equation gives the zero polynomial in S, T.
We did not check whether these cases are in the literature. The parent statement was Theorem 1.2 of
the paper (planes in hypersurfaces of large dimension), which does not reach threefolds.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2111_10976_c2

open MvPolynomial

/-- The cubic threefold with equation `P` contains a line defined over `F`. -/
def ContainsLine {F : Type} [Field F] (P : MvPolynomial (Fin 5) F) : Prop :=
  ∃ p q : Fin 5 → F, LinearIndependent F ![p, q] ∧
    bind₁ (fun i => C (p i) * X 0 + C (q i) * X 1 : Fin 5 → MvPolynomial (Fin 2) F) P = 0

/-- No singular point over the algebraic closure. -/
def IsSmooth {F : Type} [Field F] (P : MvPolynomial (Fin 5) F) : Prop :=
  ∀ x : Fin 5 → AlgebraicClosure F, aeval x P = 0 → (∀ i, aeval x (pderiv i P) = 0) → x = 0

/-- The diagonal cubic form `a₀x₀³ + ... + a₄x₄³`. -/
noncomputable def diagonal {F : Type} [Field F] (a : Fin 5 → F) : MvPolynomial (Fin 5) F :=
  ∑ i, C (a i) * X i ^ 3

/-- The cyclic cubic form `a₀x₀²x₁ + a₁x₁²x₂ + a₂x₂²x₃ + a₃x₃²x₄ + a₄x₄²x₀`. -/
noncomputable def cyclic {F : Type} [Field F] (a : Fin 5 → F) : MvPolynomial (Fin 5) F :=
  ∑ i, C (a i) * X i ^ 2 * X (i + 1)

theorem main :
    (∀ (F : Type) [Field F], Nat.card F = 7 → ∀ a : Fin 5 → F,
      IsSmooth (diagonal a) → ContainsLine (diagonal a)) ∧
    (∀ (F : Type) [Field F], Nat.card F = 8 → ∀ a : Fin 5 → F,
      IsSmooth (diagonal a) → ContainsLine (diagonal a)) ∧
    (∀ (F : Type) [Field F], Nat.card F = 9 → ∀ a : Fin 5 → F, (∀ i, a i ≠ 0) →
      IsSmooth (cyclic a) ∧ ContainsLine (cyclic a)) := by sorry

end OMA.S_arxiv_2111_10976_c2
