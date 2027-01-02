-- corrects: mo-42043
import Mathlib

/-!
MathOverflow 42043 asks for natural non-asymptotic statements about the number
of isomorphism classes of finite groups of each order. We formalize the answer
suggested by Gerry Myerson in the comments on 13 October 2010: this count is
monotone for divisibility on positive integers.
https://mathoverflow.net/questions/42043/is-there-order-to-the-number-of-groups-of-different-orders

Every group of order n can be transported to Fin n. Quotienting all group
structures on that carrier by group isomorphism forgets the labelling.
-/
namespace OMA.S_mo_42043_c2

abbrev Law (n : ℕ) := Group (Fin n)

def isoRel (n : ℕ) : Setoid (Law n) where
  r a b := Nonempty (@MulEquiv (Fin n) (Fin n) a.toMul b.toMul)
  iseqv := by
    constructor
    · intro a; exact ⟨@MulEquiv.refl _ a.toMul⟩
    · intro a b ⟨e⟩; exact ⟨@MulEquiv.symm _ _ a.toMul b.toMul e⟩
    · intro a b c ⟨e⟩ ⟨d⟩; exact ⟨@MulEquiv.trans _ _ _ a.toMul b.toMul c.toMul e d⟩

noncomputable def f (n : ℕ) := Cardinal.mk (Quotient (isoRel n))

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → m ∣ n → f m ≤ f n := by sorry

end OMA.S_mo_42043_c2
