-- corrects: mo-180697
import Mathlib

/-!
Subgroup cliques in the Paley graph, https://mathoverflow.net/questions/180697
Credit: @Harry-Jing

The source asks: for a prime p = 1 (mod 4), how large can a subgroup H of the multiplicative group of F_p be, given
that the difference of any two elements of H is a square in F_p; in particular, can one do substantially better for
subgroups than the basic estimate |A| < sqrt p + O(1), which holds for every set A with this property.

This edition is a PARTIAL answer (kind B), not the full question. It states the improvement by the constant factor
1/sqrt 2 that Felipe Voloch proposes for such subgroups in the comments under the question (he expects `c sqrt p`
with `c = 1/sqrt 2`, to be double-checked; the asker calls it a non-trivial improvement): every such subgroup H
satisfies |H| (|H| - 1) <= (p - 1)/2, that is |H| <= (1 + sqrt(2p - 1))/2. The inequality is the theorem of B. Hanson and
G. Petridis, Refined estimates concerning sumsets contained in the roots of unity, Proc. London Math. Soc. 122
(2021), https://arxiv.org/abs/1905.09134, proved there by Stepanov's method for every set A of F_p whose differences
are squares; here it is stated for the subgroups the question is about.

The earlier statement dropped the subgroup hypothesis and stated only the basic estimate |A|^2 <= p, which the
question dismisses as easy background.

NOT covered: whether subgroups admit a bound substantially better than a constant times sqrt p (for instance
o(sqrt p) or a power saving), which is the heart of the question and is open; the asker's observation of
14 September 2014 on the values of cyclotomic polynomials; the Hanson-Petridis bound for sets that are not subgroups.

Conventions: F_p is `ZMod p`, H is a `Subgroup (ZMod p)ˣ`, |H| is `Nat.card H`, squares are `IsSquare` in `ZMod p`
(0 is a square, so the condition for a = b is empty). The inequality 2 |H| (|H| - 1) <= p - 1 is written without
subtraction as 2 |H|^2 + 1 <= p + 2 |H|.
-/

namespace OMA.S_mo_180697_c2

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ H : Subgroup (ZMod p)ˣ,
    (∀ a ∈ H, ∀ b ∈ H, IsSquare ((a : ZMod p) - (b : ZMod p))) →
    2 * Nat.card H ^ 2 + 1 ≤ p + 2 * Nat.card H := by sorry

end OMA.S_mo_180697_c2
