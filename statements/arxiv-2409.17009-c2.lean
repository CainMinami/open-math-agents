-- corrects: arxiv-2409.17009
import Mathlib

/-!
# Smooth points of the Hilbert scheme of points on affine 3-space

Source: https://arxiv.org/abs/2409.17009 (version 2), Section 1.2, Conjecture 1.8: "Let S = k[x,
y, z] and [S/I] ∈ Hilb^d(A³) be a smoothable point. Then the following are equivalent (1) The
algebra S/I admits a broken Gorenstein structure. (2) The point [S/I] is smooth on the Hilbert
scheme. (3) The ideal I is licci."

**What was wrong.** The statement was Proposition 5.10 of the source, on the socle of strongly
stable monomial ideals, which is proved there.

**What changed.** Conjecture 1.8 is stated, for every field k, as in the source.

Notes.
* Smoothable means that the point is in the closure of the set of d-tuples of distinct points. Let
  K be the algebraic closure of k. The point is smoothable if and only if there is an algebra A
  over the power series ring K⟦t⟧, free of rank d as a module, with discriminant not 0 (so the
  generic fibre is étale), whose reduction modulo t is the algebra K ⊗ S/I. An embedding in A³ is
  not needed, since x, y and z lift to A.
* The smoothable component has dimension 3d, and the tangent space at [S/I] is Hom_S(I, S/I). So a
  smoothable point is smooth if and only if this space has dimension 3d over k.
* A finite algebra R over k is Gorenstein if its dual Hom_k(R, k) is a cyclic module. A finite
  module M is cocyclic if its dual is cyclic, that is, if there is a linear form on M for which no
  x ≠ 0 has φ(s x) = 0 for all s. This form of the condition is used below, for subquotients J/I
  of S.
* Broken Gorenstein structures are those of Definition 1.4. For R = S/I the submodule is J/I, the
  quotient R₀ is S/J, and the annihilator of J/I is the quotient ideal (I : J).
* Two ideals I and J are linked if J = (a : I) and I = (a : J) for a complete intersection a
  inside I. An ideal is licci if a chain of links joins it to a complete intersection (Section
  2.3). For ideals with finite codimension in S, a complete intersection is an ideal with three
  generators.
* For d = 0 the three conditions hold.
* (1) ⇒ (2) and (3) ⇒ (2) are known. The equivalence is known for monomial ideals and for d ≤ 6.
-/

namespace OMA.S_arxiv_2409_17009_c2

open scoped TensorProduct

/-- The polynomial ring k[x, y, z]. -/
abbrev Poly (k : Type) [Field k] := MvPolynomial (Fin 3) k

/-- For I ≤ J: the S-module J / I is cocyclic. -/
def IsCocyclic {k : Type} [Field k] (J I : Ideal (Poly k)) : Prop :=
  ∃ φ : Poly k →ₗ[k] k, (∀ x ∈ I, φ x = 0) ∧ ∀ x ∈ J, (∀ s, φ (s * x) = 0) → x ∈ I

/-- C is the quotient ideal (I : J). -/
def IsQuotientIdeal {k : Type} [Field k] (I J C : Ideal (Poly k)) : Prop :=
  ∀ s, s ∈ C ↔ ∀ x ∈ J, s * x ∈ I

/-- The algebra S / I has a broken Gorenstein structure (Definition 1.4 of the source). -/
inductive IsBrokenGorenstein {k : Type} [Field k] : Ideal (Poly k) → Prop
  | gorenstein (I : Ideal (Poly k)) (h : IsCocyclic ⊤ I) : IsBrokenGorenstein I
  | step (I J C : Ideal (Poly k)) (hIJ : I ≤ J) (hJ : IsCocyclic ⊤ J)
      (hK : (∃ f, J = I ⊔ Ideal.span {f}) ∨ IsCocyclic J I)
      (hC : IsQuotientIdeal I J C) (h : IsBrokenGorenstein C) : IsBrokenGorenstein I

/-- Complete intersections with finite codimension. -/
def IsCompleteIntersection {k : Type} [Field k] (a : Ideal (Poly k)) : Prop :=
  Module.Finite k (Poly k ⧸ a) ∧ ∃ f g h, a = Ideal.span {f, g, h}

/-- I and J are linked by a complete intersection. -/
def IsLinked {k : Type} [Field k] (I J : Ideal (Poly k)) : Prop :=
  ∃ a, IsCompleteIntersection a ∧ a ≤ I ∧ a ≤ J ∧ IsQuotientIdeal a I J ∧ IsQuotientIdeal a J I

/-- I is in the linkage class of a complete intersection. -/
def IsLicci {k : Type} [Field k] (I : Ideal (Poly k)) : Prop :=
  ∃ a, IsCompleteIntersection a ∧ Relation.ReflTransGen IsLinked I a

/-- The algebra S / I is smoothable. -/
def IsSmoothable {k : Type} [Field k] (I : Ideal (Poly k)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra (PowerSeries (AlgebraicClosure k)) A) (d : ℕ)
    (b : Module.Basis (Fin d) (PowerSeries (AlgebraicClosure k)) A)
    (π : A →+* AlgebraicClosure k ⊗[k] (Poly k ⧸ I)),
    Algebra.discr (PowerSeries (AlgebraicClosure k)) b ≠ 0 ∧
    Function.Surjective π ∧
    (∀ z : A, π z = 0 ↔
      z ∈ Ideal.span {algebraMap (PowerSeries (AlgebraicClosure k)) A PowerSeries.X}) ∧
    ∀ c : AlgebraicClosure k,
      π (algebraMap (PowerSeries (AlgebraicClosure k)) A (PowerSeries.C c)) = c ⊗ₜ[k] 1

/-- For smoothable points: broken Gorenstein, smooth and licci are equivalent. -/
theorem main : ∀ (k : Type) [Field k] (I : Ideal (Poly k)),
    Module.Finite k (Poly k ⧸ I) → IsSmoothable I →
    (IsBrokenGorenstein I ↔
      Module.finrank k (I →ₗ[Poly k] (Poly k ⧸ I)) = 3 * Module.finrank k (Poly k ⧸ I)) ∧
    (IsLicci I ↔
      Module.finrank k (I →ₗ[Poly k] (Poly k ⧸ I)) = 3 * Module.finrank k (Poly k ⧸ I)) := by
  sorry

end OMA.S_arxiv_2409_17009_c2
