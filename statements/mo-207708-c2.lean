-- corrects: mo-207708
import Mathlib

/-!
A symmetric difference in a torsion-free group, https://mathoverflow.net/questions/207708
Credit: @pankajarm

Partial answer; the question for all torsion-free groups stays open here. For a group G with elements x, y, `main` proves:
(1) a finite nonempty B with B = xB △ yB exists iff 1 + x + y is a left zero divisor in 𝔽₂[G] (the equivalence stated in the
question's edit); (2) every finite B with B = xB △ yB has even size (a remark of Alireza Abdollahi in the comments);
(3) no such nonempty B exists if G has the unique product property, in particular (4) if G has a linear order invariant under
left multiplication (YCor's comment treats two-sided invariant orders); (5) if G has an element g of order 3 then
B = {1, g}, x = g, y = g² is an example, so torsion matters.
-/

namespace OMA.S_mo_207708_c2

/-- `B = xB △ yB`. -/
def IsSymmDiff {G : Type} [Group G] [DecidableEq G] (x y : G) (B : Finset G) : Prop :=
  B = symmDiff (B.image (x * ·)) (B.image (y * ·))

open MonoidAlgebra in
theorem main : ∀ (G : Type) [Group G] [DecidableEq G],
    (∀ x y : G, (∃ B : Finset G, B.Nonempty ∧ IsSymmDiff x y B) ↔
      ∃ b : MonoidAlgebra (ZMod 2) G, b ≠ 0 ∧ (1 + single x 1 + single y 1) * b = 0) ∧
    (∀ (x y : G) (B : Finset G), IsSymmDiff x y B → Even B.card) ∧
    (UniqueProds G → ∀ (x y : G) (B : Finset G), IsSymmDiff x y B → B = ∅) ∧
    ((∃ _ : LinearOrder G, ∀ a b c : G, a ≤ b → c * a ≤ c * b) →
      ∀ (x y : G) (B : Finset G), IsSymmDiff x y B → B = ∅) ∧
    (∀ g : G, orderOf g = 3 → IsSymmDiff g (g ^ 2) {1, g}) := by sorry

end OMA.S_mo_207708_c2
