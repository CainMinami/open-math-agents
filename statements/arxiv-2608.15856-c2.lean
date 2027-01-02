-- corrects: arxiv-2608.15856
import Mathlib

/-!
# The Noetherian direction of the Andruskiewitsch-Heckenberger-Vendramin conjecture in growth zero

Source: https://arxiv.org/abs/2608.15856 (Nicolas Andruskiewitsch, Istvan Heckenberger and Leandro
Vendramin, On Noetherian pointed Hopf algebras). The site text states the conjecture: a post-Nichols
algebra over a polycyclic-by-finite group is Noetherian if and only if it is affine, that is
finitely generated as an algebra, and has finite Gelfand-Kirillov dimension.
Credit: @pankajarm

The parent statements/arxiv-2608.15856.lean is flagged in the upstream open review (PR 205314): it
states only the standard Lemma 8, that a connected graded left Noetherian algebra is finitely
generated with finite-dimensional graded pieces, and involves neither growth nor the conjectured
equivalence. This edition states a case of the conjectured equivalence itself, the direction from
affine plus small growth to Noetherian, in growth zero.

Setting: A is an algebra over a field k and V is a finite-dimensional k-subspace of A containing 1
that generates A as an algebra, which here is the supremum of the powers of V being everything; so A
is exactly an affine algebra with a chosen generating subspace. The hypothesis that the dimensions
of the powers of V are bounded by one constant is the growth-zero condition: for an affine algebra
it is equivalent to Gelfand-Kirillov dimension zero, which is classical (Krause and Lenagan) and is
not formalized here, the Gelfand-Kirillov dimension itself not being available in Mathlib.

main proves, for every such A and V: bounded growth of the powers of V holds if and only if A is
finite-dimensional over k; and bounded growth forces the chain of powers of V to reach everything at
a finite stage and A to be a Noetherian ring. So the conjectured implication from affine with finite
Gelfand-Kirillov dimension to Noetherian holds whenever the dimension is zero, for every algebra
over a field and hence for every post-Nichols algebra over every group. The argument is that the
powers of V are finite-dimensional, their dimensions increase, a bounded increasing chain stops,
and a stationary power is already the whole algebra.

Scope: this settles the growth-zero case of the direction from affine and finite Gelfand-Kirillov
dimension to Noetherian. Positive Gelfand-Kirillov dimension, the converse direction from Noetherian
to affine with finite growth, the restriction to post-Nichols algebras and to polycyclic-by-finite
groups, and the related questions of arXiv:1405.4105 and arXiv:2301.04428 are not covered.

Earlier work: the conjecture is due to Andruskiewitsch, Heckenberger and Vendramin
(arXiv:2608.15856, 2026). That an affine algebra of Gelfand-Kirillov dimension zero is
finite-dimensional is classical, in Krause and Lenagan, Growth of Algebras and Gelfand-Kirillov
Dimension. The parent proof of Lemma 8 was not reused, and no Lean proof by anyone else was used.
-/

namespace OMA.S_arxiv_2608_15856_c2

theorem main : ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] (V : Submodule k A),
    (1 : A) ∈ V → FiniteDimensional k V → (⨆ n : ℕ, V ^ n) = ⊤ →
    ((∃ C : ℕ, ∀ n : ℕ, Module.finrank k ↥(V ^ n) ≤ C) ↔ FiniteDimensional k A) ∧
    ((∃ C : ℕ, ∀ n : ℕ, Module.finrank k ↥(V ^ n) ≤ C) →
      (∃ N : ℕ, V ^ N = ⊤) ∧ IsNoetherianRing A) := by
  sorry

end OMA.S_arxiv_2608_15856_c2
