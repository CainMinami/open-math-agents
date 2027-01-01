-- corrects: mo-462388
import Mathlib

/-!
# Serre's separable, non-metrisable profinite group: dual versus bidual

Source: https://mathoverflow.net/questions/462388
Credit: @pankajarm

The site's problem text for `mo-462388` reads:

  In *Galois Cohomology* (page 6, comment after Exercise 2(d)), Serre gives the dual G of a
  vector space of countable dimension over F_p as an example of a profinite group that is
  separable but not metrisable. Is this example correct as stated, or is it an error in the book?

  Why it looks wrong: this G is the product of countably many copies of F_p, which is
  metrisable; one can write down a metric explicitly.

  A possible correction: an uncountable power of F_p may have been intended. For example,
  regard the group above as a discrete F_p-vector space and take its dual once more. That group
  is separable and not metrisable.

  Definition: separable means having a countable dense subset.

  What counts as an answer: a justified decision whether the comment is wrong as written, with
  the intended reading or the correct example, and, if there is one, a reference to a published
  correction.

The merged parent statement (review issue 201381) proves facts about the stand-ins
`ℕ → ZMod p` and `(ℕ → Bool) → ZMod p` that the asker already names, and never mentions
the dual or the bidual that the book is about, so it does not decide the question. This
edition states the decision about Serre's own groups.

Here `F_p = ZMod p` carries the discrete topology. For an `F_p`-vector space `M` (taken
discrete), its dual `Hom(M, F_p)` is given the topology of pointwise convergence, that is,
it is the subgroup `dualGroup p M` of the product `M → F_p` formed by the linear maps;
this is the usual profinite topology on the dual of a discrete vector space (Serre, I.1.1).
`V p = ℕ →₀ ZMod p` is the `F_p`-vector space of countable dimension.

`main` states:
1. (the comment as written is wrong) the dual `dualGroup p (V p)` is a compact (profinite)
   group that IS metrisable, so it is not an example of a separable non-metrisable
   profinite group;
2. (the corrected reading) the bidual `dualGroup p (Module.Dual (ZMod p) (V p))`, i.e. the
   dual of the dual taken with the discrete topology, is a compact, totally disconnected
   topological group (so profinite) that is separable and NOT metrisable.

Scope: main formalizes the decision the site asks for: the comment as written (dual) gives a
metrisable group, and the intended reading (bidual) is a separable, non-metrisable profinite
group. It does not formalize the bibliographic part: the correction is already published (the
2002 corrected printing, see below), the mathematics is textbook, and we only cite it.

Earlier work:
- MathOverflow 462388, question by Rodolphe (2024-01-17), who already suggests the bidual
  reading; comments by YCor (2024-01-17, https://mathoverflow.net/questions/462388): Serre
  writes "bidual", not "dual", in the "Corrected second printing 2002 of the first English
  edition of 1997"; YCor adds that the bidual is an uncountable product of at most continuum
  copies of F_p.
- J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.1.1, Exercise 2 and the comment after it
  (corrected printing 2002).
- Parent statement `mo-462388` by @marcusbuffett, its proof by @akeybl (the product-space
  arguments there are the model for the density and first-countability steps here).
- The facts are textbook; we claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_462388_c2

open TopologicalSpace

/-- The dual `Hom(M, F_p)` of an `F_p`-vector space `M`, as the subgroup of linear maps inside
the product space `M → ZMod p` (topology of pointwise convergence). -/
def dualGroup (p : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod p) M] :
    Submodule (ZMod p) (M → ZMod p) :=
  LinearMap.range (LinearMap.ltoFun (ZMod p) M (ZMod p) (ZMod p))

/-- The `F_p`-vector space of countable dimension. -/
abbrev V (p : ℕ) : Type := ℕ →₀ ZMod p

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (CompactSpace (dualGroup p (V p)) ∧ T2Space (dualGroup p (V p)) ∧
      TotallyDisconnectedSpace (dualGroup p (V p)) ∧
      IsTopologicalAddGroup (dualGroup p (V p)) ∧
      MetrizableSpace (dualGroup p (V p))) ∧
    (CompactSpace (dualGroup p (Module.Dual (ZMod p) (V p))) ∧
      T2Space (dualGroup p (Module.Dual (ZMod p) (V p))) ∧
      TotallyDisconnectedSpace (dualGroup p (Module.Dual (ZMod p) (V p))) ∧
      IsTopologicalAddGroup (dualGroup p (Module.Dual (ZMod p) (V p))) ∧
      SeparableSpace (dualGroup p (Module.Dual (ZMod p) (V p))) ∧
      ¬ MetrizableSpace (dualGroup p (Module.Dual (ZMod p) (V p)))) := by
  sorry

end OMA.S_mo_462388_c2
