-- corrects: arxiv-1801.01942
import Mathlib

/-!
# Vanishing theorems for representation homology and the derived cotangent complex: the sharp surface bound for the multiplicative group

Source: https://arxiv.org/abs/1801.01942 (Yuri Berest, Ajay C. Ramadoss, Wai-kit Yeung, 2018-01-05)
Credit: @pankajarm

## The question
Conjecture in the introduction of the paper: For any complex connected reductive affine algebraic
group G, (i) HR_i(T^2, G) = 0 for all i > rank G; (ii) if g ≥ 2, then HR_i(Σ_g, G) = 0 for all
i > dim Z(G). Here Σ_g is the closed surface of genus g, T^2 = Σ_1, and Z(G) is the center of G.
To our knowledge the conjecture is open for general G.

## What is stated
This is BACKGROUND: the one group G = GL_1 (the multiplicative group), a case which the paper itself
settles in the example on tori of its section on vanishing theorems.
For a field k of characteristic zero and every genus g ≥ 1:
1. HR_i(Σ_g, GL_1) = 0 for all i > 1. For this group rank G = dim Z(G) = 1, so this is part (i) for g = 1
   and part (ii) for g ≥ 2.
2. HR_1(Σ_g, GL_1) is not zero, so the bound cannot be lowered.

Conventions. The homology is defined, for a commutative Hopf algebra A = O(G), as the group
Tor_i^{O(G)}(O(G^(2g)), k), where O(G) acts on O(G^(2g)) through the map dual to the product of commutators
[a_1, b_1] ... [a_g, b_g], and on k through the counit. The paper defines HR_i as the homotopy of the
derived representation scheme, which for surfaces is the homotopy pushout of the diagram
k ← O(G) → O(G^(2g)); the homotopy of that pushout is this Tor. The Tor formula is used as the
definition here; its agreement with the derived scheme is not proved in Lean. The coordinate ring of GL_1 is the
ring of Laurent polynomials with its usual Hopf structure.

Not covered: every other connected reductive group, including tori of rank at least 2, GL_n for n ≥ 2 and
all semisimple groups. Nothing new about the conjecture is claimed.

## How it is settled
As in the example of the paper. The group is commutative, so the product of commutators is the trivial map and
T - 1 acts as zero on O(G^(2g)). The module k has the free resolution 0 → O(G) → O(G) → k → 0
whose first map is multiplication by T - 1. Hence Tor_i vanishes for i > 1, and Tor_1 is O(G^(2g)),
which is not zero. Only the Lean proof is new.

## Earlier work
The parent stated the exactness of a cyclic norm complex, a step in the proof of Lemma 5.5 of the paper, which
involves neither surfaces nor representation homology; this was pointed out in issue 267246 by CydeWeys.
The paper also records that part (i) is known for all GL_n, and that part (ii) was checked by
computer for GL_2 and SL_2 in genus 2 and 3.
-/

namespace OMA.S_arxiv_1801_01942_c2
open scoped TensorProduct
open WithConv

/-- The coordinate ring `O(G^(2g))` of the variety of `2g`-tuples of points of `G = Spec A`: a tensor
power of `A` over `k`, one factor for each generator `a_j = (j, false)`, `b_j = (j, true)`. -/
abbrev RepRing (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] (g : ℕ) : Type :=
  ⨂[k] _ : Fin g × Bool, A

/-- The `i`-th coordinate of the universal `2g`-tuple, a point of `G` with values in `O(G^(2g))`.
`WithConv (A →ₐ[k] B)` is the set `G(B)` with the group law of `G` (convolution). -/
noncomputable def univPoint (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] (g : ℕ)
    (i : Fin g × Bool) : WithConv (A →ₐ[k] RepRing k A g) :=
  toConv (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin g × Bool => A) i)

/-- The inverse of `univPoint` in the group law of `G`: precomposition with the antipode of `A`. -/
noncomputable def univPointInv (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] (g : ℕ)
    (i : Fin g × Bool) : WithConv (A →ₐ[k] RepRing k A g) :=
  toConv ((univPoint k A g i).ofConv.comp (HopfAlgebra.antipodeAlgHom k A))

/-- The map `O(G) → O(G^(2g))` dual to `(a_1, b_1, ..., a_g, b_g) ↦ [a_1, b_1] ... [a_g, b_g]`, where
`[a, b] = a b a⁻¹ b⁻¹`; the products are taken in the group law of `G`. -/
noncomputable def surfaceWord (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] (g : ℕ) :
    A →ₐ[k] RepRing k A g :=
  ofConv (List.ofFn fun j : Fin g =>
    univPoint k A g (j, false) * univPoint k A g (j, true) *
      univPointInv k A g (j, false) * univPointInv k A g (j, true)).prod

/-- Representation homology `HR_i(Σ_g, G)` of the closed surface of genus `g`, for `G = Spec A`, by the
formula `Tor_i^{O(G)}(O(G^(2g)), k)`. Here `O(G^(2g))` is an `O(G)`-module through `surfaceWord` and
`k` is one through the counit (evaluation at the unit of `G`). -/
noncomputable def HR (k A : Type) [Field k] [CommRing A] [HopfAlgebra k A] (g i : ℕ) :
    ModuleCat.{0} A :=
  ((CategoryTheory.Tor (ModuleCat.{0} A) i).obj
    ((ModuleCat.restrictScalars (surfaceWord k A g).toRingHom).obj
      (ModuleCat.of (RepRing k A g) (RepRing k A g)))).obj
    ((ModuleCat.restrictScalars (Bialgebra.counitAlgHom k A).toRingHom).obj (ModuleCat.of k k))

theorem main : ∀ (k : Type) [Field k] [CharZero k] (g : ℕ), 1 ≤ g →
    (∀ i, 1 < i → Subsingleton (HR k (LaurentPolynomial k) g i)) ∧
    Nontrivial (HR k (LaurentPolynomial k) g 1) := by
  sorry

end OMA.S_arxiv_1801_01942_c2
