-- corrects: arxiv-2311.01144
import Mathlib

/-!
# Is a polytope not stably rational if it contains one that is not stably rational?

Source: https://arxiv.org/abs/2311.01144 (version 1), abstract: "we ask whether being non-stably
rational is preserved under inclusions". The precise form is that of Theorem 4.1, which answers the
question up to dimension 4: "Let δ ⊂ Δ be lattice polytopes with dim Δ ≤ 4, δ not stably rational,
δ ⊄ ∂Δ. Then Δ is also not stably rational."

**What was wrong.** The statement was Lemma 5.6 of the source, a sum of binomial coefficients. No
polytope and no variety appeared.

**What changed.** The question is stated in every dimension, with the answer yes. The source asks
the question and does not conjecture an answer for dimension 5 and more, so that a disproof would
settle it too. Two obstacles are the questions (Q1) and (Q2) in Section 2.4 of the source.

Notes.
* The condition that δ is not contained in the boundary of Δ is in Theorem 4.1 and in the
  introduction of the source. It is needed: a pyramid of height 1 over δ has lattice width 1, so it
  is rational (Example 2.4 of the source), and δ is one of its faces. The boundary is the relative
  one.
* A lattice polytope in ℝⁿ is given by the finite set S of its lattice points. S is such a set if
  it is not empty and contains all lattice points of its convex hull.
* Definition 2.3 and the lines before it: Δ is stably rational if, for a general Laurent polynomial
  f with Newton polytope Δ, the zero set Z°(f) in the torus (ℂ^×)ⁿ is stably rational. General
  means: for the coefficient vectors in a nonempty Zariski open subset of the space of all
  coefficient vectors on S. The open set can be made smaller, so it is enough to take the
  complement of the zero set of one polynomial P ≠ 0.
* Z°(f) is the spectrum of ℂ[x₁^±1, ..., x_n^±1] / (f). It is stably rational if this ring A is a
  domain and the fraction field of A[t₁, ..., t_l] is isomorphic over ℂ to a field of rational
  functions ℂ(s₁, ..., s_m) for some l and m (Definition 1.1). If A is not a domain, Z°(f) is empty
  or not irreducible for a general f, and so it is not stably rational.
* If δ has a smaller dimension than n, Z°(f) is the product of the zero set in the torus of δ and
  of a torus. This does not change stable rationality.
* The source works over an algebraically closed field of characteristic 0. Here the field is ℂ, as
  in the introduction of the source.
-/

namespace OMA.S_arxiv_2311_01144_c2

/-- A lattice point as a point of ℝⁿ. -/
def toReal {n : ℕ} (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ)

/-- The convex hull in ℝⁿ of a finite set of lattice points. -/
def hull {n : ℕ} (S : Finset (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (toReal '' (S : Set (Fin n → ℤ)))

/-- S is the set of all lattice points of a lattice polytope. -/
def IsPolytope {n : ℕ} (S : Finset (Fin n → ℤ)) : Prop :=
  S.Nonempty ∧ ∀ m : Fin n → ℤ, toReal m ∈ hull S → m ∈ S

/-- The Laurent polynomial with the coefficient vector c on S. -/
noncomputable def laurent {n : ℕ} (S : Finset (Fin n → ℤ)) (c : S → ℂ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  ∑ m : S, AddMonoidAlgebra.single (m : Fin n → ℤ) (c m)

/-- The ring of regular functions on the zero set of f in the torus. -/
abbrev CoordRing {n : ℕ} (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) : Type :=
  AddMonoidAlgebra ℂ (Fin n → ℤ) ⧸ Ideal.span {f}

/-- The zero set of f in the torus is a stably rational variety. -/
def ZeroSetStablyRational {n : ℕ} (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) : Prop :=
  IsDomain (CoordRing f) ∧ ∃ l m : ℕ,
    Nonempty (FractionRing (MvPolynomial (Fin l) (CoordRing f)) ≃ₐ[ℂ]
      FractionRing (MvPolynomial (Fin m) ℂ))

/-- The polytope with the lattice points S is stably rational: the zero set of a general Laurent
polynomial with exponents in S is stably rational. -/
def StablyRational {n : ℕ} (S : Finset (Fin n → ℤ)) : Prop :=
  ∃ P : MvPolynomial S ℂ, P ≠ 0 ∧
    ∀ c : S → ℂ, MvPolynomial.eval c P ≠ 0 → ZeroSetStablyRational (laurent S c)

/-- If the lattice polytope of S is not stably rational and is contained in the lattice polytope of
T, but not in its boundary, then the lattice polytope of T is not stably rational. -/
theorem main : ∀ (n : ℕ) (S T : Finset (Fin n → ℤ)), IsPolytope S → IsPolytope T → S ⊆ T →
    (hull S ∩ intrinsicInterior ℝ (hull T)).Nonempty →
    ¬ StablyRational S → ¬ StablyRational T := by
  sorry

end OMA.S_arxiv_2311_01144_c2
