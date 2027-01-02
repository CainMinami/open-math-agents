-- corrects: arxiv-1812.10258
import Mathlib

/-!
# Divisibility of Lee's class and its relation with Rasmussen's invariant: the question for positive diagrams

Source: https://arxiv.org/abs/1812.10258 (T. Sano, 2018)
Credit: @pankajarm

## The question
For an integral domain R and a nonzero non-unit c in R, the paper defines k_c(D) as the exponent of the largest power of c that
divides Lee's class [alpha(D, o)] in the homology H_c(D; R) of a link diagram D (modulo torsion), and shows that
s-bar_c(L) := 2 k_c(D) + w(D) - r(D) + 1 is a link invariant, with w the writhe and r the number of Seifert circles. Main question:
'Does s-bar_c coincide with s for any (R, c)?', where s is Rasmussen's invariant.

## What is stated
This is a PARTIAL result: the comparison at the level of positive diagrams (all crossings positive), for every (R, c). It is known:
for positive diagrams the paper proves k_c(D) = 0, and Rasmussen computed s.
Conventions. The theory is built from A = R[X]/((X - u)(X - v)) with c = v - u. For a positive diagram the cube of resolutions starts
with the oriented resolution, in homological degree 0. So the chains of degree 0 are the tensor power of A over the Seifert
circles, there are no chains of degree -1, and the differential on degree 0 has one component for each crossing, which
merges the two circles at the crossing: it identifies X on the two circles. Thus H^0 is the space of cocycles of degree 0 (a submodule
of a free module, so there is no torsion to discard), and only
the following part of the diagram matters: the Seifert circles, the crossings with the two circles they join, and the two-colouring
of the circles by X - u and X - v, which differs across each crossing. Lee's class is the product of the colours.
For every such diagram D, with w crossings and r circles:
1. For every domain R and u, v in R with c = v - u nonzero and not a unit, Lee's class is a cocycle, and the
   largest k such that it is c^k times a cocycle is k = 0.
2. In Lee's theory over the rationals (u = -1, v = 1, c = 2), filtered by the quantum degree (the circle factors 1 and X have
   degree 1 and -1, and w is added), the largest j such that Lee's class lies in filtration level j is j = w - r.
3. So 2 k + w - r + 1 = j + 1 for these k and j. For a knot, j + 1 is Rasmussen's s, by his theorem that the filtration
   degree of Lee's class is s - 1.
Not covered: diagrams with a negative crossing, where homology is a proper quotient and k_c can be positive; so nothing
is said here about knots without a positive diagram. (The paper itself also treats quasi-positive knots and the case (Q[h], h), and the
later paper arXiv:2211.02494 bears on the question; none of this is formalized here.) The invariance of s-bar_c and of s, the theorem quoted in 3, and the
passage from a planar diagram to the data above are not formalized.

## How it is settled
Modulo X_a = X_b, for circles a and b of different colours, the product contains (X - u)(X - v) = 0, so the class is a cocycle. The
functional that reads off the coefficient of the product of all X takes the value 1 on Lee's class. So a power c^k that
divides it is a unit, and k = 0; and this functional vanishes on filtration levels above w - r. Part 1 is the proposition of
the paper on positive diagrams; only the Lean proof is new.

## Earlier work
The parent statement is Lemma 2.17 of the paper, on twisting the algebra by a unit, which the paper proves. Review
issue 197123 by CydeWeys, confirmed by mradon1337 and jswiergo.
-/

namespace OMA.S_arxiv_1812_10258_c2

open scoped TensorProduct

/-- The data of a positive link diagram used in homological degree 0. -/
structure PositiveDiagram where
  /-- Seifert circles -/
  Circle : Type
  /-- crossings, all positive -/
  Crossing : Type
  [fintypeCircle : Fintype Circle]
  [decEqCircle : DecidableEq Circle]
  [fintypeCrossing : Fintype Crossing]
  /-- the two circles at a crossing -/
  fst : Crossing → Circle
  /-- the two circles at a crossing -/
  snd : Crossing → Circle
  /-- the two-colouring of the circles -/
  colour : Circle → Bool
  colour_ne : ∀ e, colour (fst e) ≠ colour (snd e)

/-- The circles of a diagram form a finite type. -/
instance (D : PositiveDiagram) : Fintype D.Circle := D.fintypeCircle
/-- Equality of circles is decidable. -/
instance (D : PositiveDiagram) : DecidableEq D.Circle := D.decEqCircle
/-- The crossings of a diagram form a finite type. -/
instance (D : PositiveDiagram) : Fintype D.Crossing := D.fintypeCrossing

/-- The writhe of a positive diagram. -/
def PositiveDiagram.w (D : PositiveDiagram) : ℤ := Fintype.card D.Crossing
/-- The number of Seifert circles. -/
def PositiveDiagram.r (D : PositiveDiagram) : ℤ := Fintype.card D.Circle

section
variable {R : Type} [CommRing R] (u v : R) (D : PositiveDiagram)

/-- The Frobenius algebra R[X]/((X - u)(X - v)), that is, X^2 = -uv + (u + v) X. -/
abbrev Frob : Type := QuadraticAlgebra R (-(u * v)) (u + v)

/-- The element X. -/
def frobX : Frob u v := ⟨0, 1⟩

/-- Chains of homological degree 0: one tensor factor for each Seifert circle. -/
abbrev Chains : Type := ⨂[R] _i : D.Circle, Frob u v

/-- The element X in the factor of the circle i. -/
noncomputable def Xat (i : D.Circle) : Chains u v D :=
  PiTensorProduct.singleAlgHom (R := R) (A := fun _ : D.Circle => Frob u v) i (frobX u v)

/-- The component of the differential at the crossing e, which merges its two circles. -/
noncomputable def merge (e : D.Crossing) :
    Chains u v D →ₐ[R] Chains u v D ⧸ Ideal.span {Xat u v D (D.fst e) - Xat u v D (D.snd e)} :=
  Ideal.Quotient.mkₐ R _

/-- Cocycles of degree 0, which are also the homology of degree 0. -/
noncomputable def cocycles : Submodule R (Chains u v D) := ⨅ e, LinearMap.ker (merge u v D e).toLinearMap

/-- Lee's class: the product of the colours X - u and X - v of the circles. -/
noncomputable def lee : Chains u v D := PiTensorProduct.tprod R fun i : D.Circle =>
  frobX u v - algebraMap R (Frob u v) (if D.colour i then u else v)

/-- k is the (v - u)-divisibility of Lee's class in homology. -/
def IsDivisibility (k : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ z ∈ cocycles u v D, (v - u) ^ k • z = lee u v D} k

/-- The filtration level j, spanned by the products of factors 1 and X of quantum degree at least j. -/
noncomputable def level (j : ℤ) : Submodule R (Chains u v D) :=
  Submodule.span R {z | ∃ S : Finset D.Circle, j ≤ D.r - 2 * (S.card : ℤ) + D.w ∧
    z = PiTensorProduct.tprod R fun i : D.Circle => if i ∈ S then frobX u v else 1}

/-- j is the filtration degree of Lee's class. -/
def IsFiltrationDegree (j : ℤ) : Prop := IsGreatest {j : ℤ | lee u v D ∈ level u v D j} j

end

theorem main : ∀ D : PositiveDiagram,
    (∀ (R : Type) [CommRing R] [IsDomain R] (u v : R), v - u ≠ 0 → ¬ IsUnit (v - u) →
      lee u v D ∈ cocycles u v D ∧ ∀ k : ℕ, IsDivisibility u v D k ↔ k = 0) ∧
    (∀ j : ℤ, IsFiltrationDegree (-1 : ℚ) 1 D j ↔ j = D.w - D.r) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (u v : R), v - u ≠ 0 → ¬ IsUnit (v - u) →
      ∀ (k : ℕ) (j : ℤ), IsDivisibility u v D k → IsFiltrationDegree (-1 : ℚ) 1 D j →
        2 * (k : ℤ) + D.w - D.r + 1 = j + 1) := by
  sorry

end OMA.S_arxiv_1812_10258_c2
