-- corrects: mo-356586
import Mathlib.Init

/-!
Regularity and the monomial example, https://mathoverflow.net/questions/356586
Credit: @pankajarm
Background for Li Li's example (xy²,z³), generalized to (xy^m,z^n) with m,n positive.
We encode standard degree-t monomials by their z exponent and a label for x,y.
The encoding is injective, and fills the n by (m+1) rectangle exactly when
t ≥ m+n−1. Thus the example reaches nine standard monomials starting in degree
four. This computes the stabilization threshold without formalizing sheaf cohomology.
-/

namespace OMA.S_mo_356586_c2

def Standard (m n t x y z : Nat) : Prop :=
  x + y + z = t ∧ z < n ∧ (x = 0 ∨ y < m)

def labelXY (m x y : Nat) : Nat := if x = 0 then m else y

theorem main : ∀ m n t : Nat, 0 < m → 0 < n →
    (∀ x y z : Nat, Standard m n t x y z → labelXY m x y ≤ m) ∧
    (∀ x y z u v : Nat, Standard m n t x y z → Standard m n t u v z →
      labelXY m x y = labelXY m u v → x = u ∧ y = v) ∧
    ((∀ z j : Nat, z < n → j ≤ m →
      ∃ x y : Nat, Standard m n t x y z ∧ labelXY m x y = j) ↔
      m + n - 1 ≤ t) := by sorry

end OMA.S_mo_356586_c2
