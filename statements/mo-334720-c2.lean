-- corrects: mo-334720
import Mathlib

/-!
Fundamental group of formal punctured disc and punctured affine line, https://mathoverflow.net/questions/334720
Credit: @Harry-Jing

What the source asks: is it possible to show directly that the punctured affine line over the complex numbers and
`Spec C((t))` have the same etale fundamental group? This edition states the question itself, with the answer yes, for
the punctured line: base change along `C[t, 1/t] -> C((t))` is an equivalence between finite etale `C[t, 1/t]`-algebras
and finite etale `C((t))`-algebras, and for every geometric point `x` of `Spec C((t))` the induced map
`pi_1(Spec C((t)), x) -> pi_1(A^1 minus 0, x)` is an isomorphism of topological groups.

Whose result: the post has no answer; the statement is classical (in characteristic zero every connected finite etale
cover of the punctured line is a Kummer cover), the comments of the thread propose exactly this extension of covers.
The direct argument of the accompanying proof (the covers are recovered as the vectors that are finite under
`t d/dt`) is written for this edition.

What the earlier statement got wrong: it only classified the finite extensions of the field `C((t))`; the punctured
line, its finite etale covers and the two fundamental groups did not occur in it.

Not covered: the last question of the post (punctured affine spaces of higher dimension) and the etale homotopy type.

Conventions. Both schemes are affine, so a finite etale cover is given by its finite etale algebra: Mathlib's category
`CommAlgCat.FiniteEtale R` is the opposite of the category of finite etale covers of `Spec R`. A geometric point is an
algebraically closed field `O` with an algebra structure; `CommAlgCat.FiniteEtale.fiber R O` is the fibre functor, which
sends the cover given by `A` to the finite set of `R`-algebra maps `A -> O`; the etale fundamental group is the group of
automorphisms of the fibre functor, with Mathlib's profinite topology (the definition of SGA 1). All algebras live in
`Type`.
-/

namespace OMA.S_mo_334720_c2

open CategoryTheory CommAlgCat

open scoped LaurentPolynomial LaurentSeries

/-- The map `C[t, 1/t] -> C((t))` that sends `t` to `t`: the inclusion of the formal punctured disc around the origin
into the punctured affine line. -/
noncomputable def expansion : ℂ[T;T⁻¹] →+* ℂ⸨X⸩ :=
  LaurentPolynomial.eval₂ (algebraMap ℂ ℂ⸨X⸩)
    (Units.mk0 (HahnSeries.single (1 : ℤ) (1 : ℂ)) (HahnSeries.single_ne_zero one_ne_zero))

/-- `C((t))` as an algebra over the coordinate ring `C[t, 1/t]` of the punctured affine line. -/
noncomputable instance : Algebra ℂ[T;T⁻¹] ℂ⸨X⸩ := expansion.toAlgebra

/-- The etale fundamental group of `Spec R` at the geometric point given by `R -> O`: the automorphism group of the
fibre functor on finite etale covers (a topological group, by Mathlib's instances). -/
abbrev PiOne (R : Type) [CommRing R] (O : Type) [Field O] [Algebra R O] : Type 1 :=
  Aut (FiniteEtale.fiber.{0} R O)

/-- The map induced on fundamental groups by `Spec S -> Spec R`, at a geometric point `O` of `Spec S`: an automorphism of
the fibre functor of `Spec S` acts on the fibre of a cover of `Spec R` through the fibre of the cover pulled back to
`Spec S`, which is the same set. -/
noncomputable def piOneMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (O : Type) [Field O]
    [Algebra R O] [Algebra S O] [IsScalarTower R S O] : PiOne S O →* PiOne R O :=
  (FiniteEtale.fiberIsoBaseChangeFiber.{0} R O S).symm.conjAut.toMonoidHom.comp
    (((Functor.whiskeringLeft _ _ _).obj (FiniteEtale.baseChange.{0} R S).op).mapAut
      (FiniteEtale.fiber.{0} S O))

theorem main :
    (FiniteEtale.baseChange.{0} ℂ[T;T⁻¹] ℂ⸨X⸩).IsEquivalence ∧
    ∀ (O : Type) [Field O] [IsAlgClosed O] [Algebra ℂ[T;T⁻¹] O] [Algebra ℂ⸨X⸩ O]
      [IsScalarTower ℂ[T;T⁻¹] ℂ⸨X⸩ O],
      IsHomeomorph (piOneMap ℂ[T;T⁻¹] ℂ⸨X⸩ O) := by sorry

end OMA.S_mo_334720_c2
