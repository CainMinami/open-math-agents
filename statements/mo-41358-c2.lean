-- corrects: mo-41358
import Mathlib.Init

/-!
The integral splitting obstruction for C₂, https://mathoverflow.net/questions/41358
Credit: @pankajarm
Background for Alex B.'s second difficulty. For every additive involution T on
an integer coordinate module, x is a sum of integral plus and minus eigenvectors
exactly when x + Tx is coordinatewise even. Every double splits, and a splitting
when it exists is unique. This treats the lattice obstruction and makes no
assertion about the values of Artin L-functions or regulators.
-/

namespace OMA.S_mo_41358_c2

def addV {I : Type} (x y : I → Int) : I → Int := fun i => x i + y i

def Split {I : Type} (T : (I → Int) → I → Int) (x p m : I → Int) : Prop :=
  addV p m = x ∧ T p = p ∧ ∀ i, T m i = -m i

theorem main : ∀ (I : Type) (T : (I → Int) → I → Int),
    (∀ x y, T (addV x y) = addV (T x) (T y)) → (∀ x, T (T x) = x) →
    ∀ x : I → Int,
    ((∃ p m, Split T x p m) ↔ ∀ i, 2 ∣ x i + T x i) ∧
    (∃ p m, Split T (addV x x) p m) ∧
    (∀ p m q r, Split T x p m → Split T x q r → p = q ∧ m = r) := by sorry

end OMA.S_mo_41358_c2
