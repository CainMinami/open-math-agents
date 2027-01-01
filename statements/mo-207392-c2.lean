-- corrects: mo-207392
import Mathlib

/-!
# Do discrete valuation rings correspond to local rings of points in fibre?
Source: https://mathoverflow.net/questions/207392, asked by kesa (cross-posted without answers at
https://math.stackexchange.com/q/1291028).

Let φ : C → C' be a surjective morphism of projective curves, let Q ∈ C' be a smooth point and
suppose every point of the fibre φ⁻¹(Q) is smooth, so that O_{C',Q} and the O_{C,P} with φ(P) = Q
are discrete valuation rings. The question is whether every discrete valuation ring of the function
field k(C) that contains O_{C',Q} is equal to O_{C,P} for some P in φ⁻¹(Q). The follow-up requests
(extra assumptions, a counterexample) apply only if the answer is no, so `main` is the yes-or-no
claim itself.

The earlier statement mo-207392 allowed R to be any DVR subring of k(C), without asking that its
fraction field be k(C). Then the image of O_{C',Q} itself is such an R, and for φ of degree above one
the claim fails for a reason the asker excludes.

How `main` matches the question.
* Curves. A curve over k is an integral scheme C with a structure morphism s : C → Spec k that is
  proper, and with `topologicalKrullDim C = 1`. Projective curves are proper, and conversely a proper
  scheme of dimension at most one over a field is projective (Stacks Project, Tag 0A26), so this is
  the same class of curves. The field k is algebraically closed, as in the asker's self-answer. The
  morphism φ is a morphism over k (`φ ≫ s' = s`) that is surjective on points.
* Smooth points. Points of a curve in the classical sense are its closed points. The asker uses
  smoothness only through the fact he states, that the local rings at Q and at the points of the
  fibre are DVRs, and the hypotheses `hQ` and `hfibre` say exactly this. A point whose local ring is
  a DVR is not the generic point (whose local ring is a field), hence is a closed point. For a closed
  point of a curve over an algebraically closed field, the local ring is a DVR if and only if the
  point is smooth (Hartshorne, Algebraic Geometry, I.5.1 and I.6.2A).
* DVRs of k(C). The asker's self-answer works with the discrete valuation rings of the function
  field k(C) in the sense of Stichtenoth and Hartshorne I.6: subrings R of k(C) that are discrete
  valuation rings with fraction field k(C) (`hR`, `hRK`). In the comments on David Lampert's answer
  the asker also asks for R to lie in k(C), and doubts that DVRs of an intermediate function field
  qualify. Such an R containing O_{C',Q} automatically contains k, because O_{C',Q} does.
* "R contains O_{C',Q}" means that R contains the image of O_{C',Q} under O_{C',Q} ⊆ k(C') → k(C),
  where k(C') → k(C) is the pullback of rational functions along φ (`functionFieldMap`).
* "R is of the form O_{C,P}" means that R is the image of O_{C,P} under O_{C,P} ⊆ k(C).
Points are points of the underlying schemes, and local rings are stalks of the structure sheaves.

Prior work: the asker's self-answer https://mathoverflow.net/a/207424 outlines the argument (intersect
R with k(C'), then use Hartshorne I.6.4 to see that the point under R is Q) and settles the case of a
smooth curve C, but leaves open why R corresponds to a point of C when C is singular. David
Lampert's answer https://mathoverflow.net/a/207403 and its comments give DVRs transcendental over
k(C'), which do not lie in k(C), and x-adic DVRs of an intermediate field k(C'') ⊂ k(C), whose
fraction field is not k(C); the asker excludes the first kind and questions the second. The missing
step is the existence of a center of R on C, which is the valuative criterion of properness
(Hartshorne II.4.7 and Exercise II.4.5). No other public answer was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_207392_c2

open CategoryTheory AlgebraicGeometry

universe u

/-- The pullback of rational functions `k(Y) → k(X)` along a morphism `f : X ⟶ Y` of integral
schemes that is surjective on points. Surjectivity makes `f` send the generic point of `X` to the
generic point of `Y`, and the map is the stalk map of `f` at the generic point of `X`. -/
noncomputable def functionFieldMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : Function.Surjective f.base) : Y.functionField →+* X.functionField := by
  have h : f.base (genericPoint X) = genericPoint Y := by
    apply IsGenericPoint.eq _ (genericPoint_spec Y)
    simpa [Set.image_univ, hf.range_eq] using (genericPoint_spec X).image f.continuous
  exact (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap (genericPoint X)).hom

/-- Let `k` be an algebraically closed field, let `C` and `C'` be curves over `k` (integral, proper
over `k`, of dimension one) and let `φ : C ⟶ C'` be a surjective morphism over `k`. Let `Q ∈ C'` be a
point whose local ring is a DVR, and suppose that the local ring of every point `P` with `φ P = Q` is
a DVR. Then every DVR `R` of the function field `k(C)` (a subring with fraction field `k(C)`) which
contains the image of `O_{C',Q}` is the local ring `O_{C,P}` of some point `P` with `φ P = Q`. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (C C' : Scheme.{u}) [IsIntegral C] [IsIntegral C']
    (s : C ⟶ Spec (CommRingCat.of k)) (s' : C' ⟶ Spec (CommRingCat.of k))
    [IsProper s] [IsProper s']
    (hC : topologicalKrullDim C = 1) (hC' : topologicalKrullDim C' = 1)
    (φ : C ⟶ C') (hφk : φ ≫ s' = s) (hφ : Function.Surjective φ.base)
    (Q : C') (hQ : IsDiscreteValuationRing (C'.presheaf.stalk Q))
    (hfibre : ∀ P : C, φ.base P = Q → IsDiscreteValuationRing (C.presheaf.stalk P))
    (R : Subring C.functionField) (hR : IsDiscreteValuationRing R)
    (hRK : IsFractionRing R C.functionField)
    (hcontains : ∀ x : C'.presheaf.stalk Q,
      functionFieldMap φ hφ (algebraMap (C'.presheaf.stalk Q) C'.functionField x) ∈ R),
    ∃ P : C, φ.base P = Q ∧
      R = (algebraMap (C.presheaf.stalk P) C.functionField).range := by
  sorry

end OMA.S_mo_207392_c2
