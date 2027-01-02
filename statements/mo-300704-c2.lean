-- corrects: mo-300704
import Mathlib.Init

/-!
The quotient by swapped inversion, https://mathoverflow.net/questions/300704
Credit: @pankajarm
Partial answer to Dimitri Koshelev's question at the level of point sets.
For any involution n on E, in particular elliptic curve negation, changing
the second coordinate by n gives a bijection from the orbit set of
(x,y) ↦ (n y,n x) to the symmetric square of E. It takes (x,n x) to
the double point (x,x). No scheme or K3 classification is asserted.
-/

namespace OMA.S_mo_300704_c2

def twisted {E : Type} (n : E → E) (p q : E × E) : Prop :=
  q = (n p.2, n p.1)

def swapPair {E : Type} (p q : E × E) : Prop :=
  q = (p.2, p.1)

theorem main : ∀ {E : Type} (n : E → E), (∀ x, n (n x) = x) →
    ∃ (F : Quot (twisted n) → Quot (@swapPair E))
      (G : Quot (@swapPair E) → Quot (twisted n)),
      (∀ p, G (F p) = p) ∧ (∀ p, F (G p) = p) ∧
      (∀ x y, F (Quot.mk _ (x,y)) = Quot.mk _ (x,n y)) ∧
      (∀ x, F (Quot.mk _ (x,n x)) = Quot.mk _ (x,x)) := by sorry

end OMA.S_mo_300704_c2
