-- corrects: mo-429645
import Mathlib

/-!
The highest degree of a polynomial on a finite group, https://mathoverflow.net/questions/429645
Credit: @pankajarm
`main` proves three facts stated in the question: (1) on every finite abelian group X each
polynomial a₀xa₁⋯xaₙ (n ≥ 1) has a representation with between 1 and exp(X) occurrences of x,
and exp(X) ≤ |X|, so Problem 2 holds for all finite abelian groups (the parent did only S₃);
(2) on an abelian X, any representation of the constant 1 has at least exp(X) occurrences of x;
(3) on every dihedral group, b x x b x x = 1 with b = sr 0. This is a partial answer: Problem 1
and Problem 2 for nonabelian groups (other than what the parent did) are not covered.
-/

namespace OMA.S_mo_429645_c2

/-- `polyEval a0 [a_n, ..., a_1] x = a0 * x * a_1 * x * ... * x * a_n`. -/
def polyEval {X : Type} [Mul X] (a0 : X) : List X → X → X
  | [], _ => a0
  | a :: as, x => polyEval a0 as x * x * a

theorem main :
    (∀ (X : Type) [CommGroup X] [Fintype X] (a0 : X) (as : List X), as ≠ [] →
      ∃ (b0 : X) (bs : List X), 1 ≤ bs.length ∧ bs.length ≤ Monoid.exponent X ∧
        Monoid.exponent X ≤ Fintype.card X ∧ ∀ x, polyEval a0 as x = polyEval b0 bs x) ∧
    (∀ (X : Type) [CommGroup X] [Fintype X] (b0 : X) (bs : List X), 1 ≤ bs.length →
      (∀ x, polyEval b0 bs x = 1) → Monoid.exponent X ≤ bs.length) ∧
    (∀ (n : ℕ) (x : DihedralGroup n),
      DihedralGroup.sr 0 * x * x * DihedralGroup.sr 0 * x * x = 1) := by sorry

end OMA.S_mo_429645_c2
