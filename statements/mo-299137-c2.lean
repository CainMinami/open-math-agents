-- corrects: mo-299137
import Mathlib

/-!
Does this variant of singular chains have a name?, https://mathoverflow.net/questions/299137
Credit: @pankajarm
Partial answer to the question's claim that the variant agrees with singular homology for nice spaces.
`main` works with unnormalized chains Sin_p(A) = C(Δ^p, A) and proves:
(1) for a topological abelian group A, in degree 0, two points of A are homologous iff a path joins them, so H_0 of the variant is π_0(A);
(2) for X finite discrete, the R-module X → R with the product topology, with x ↦ Pi.single x 1, has the
universal property of the free topological module RX (continuous R-actions, no separation axiom);
(3) for a topological commutative ring R, the map C_p(X;R) → Sin_p(RX) is bijective for all p and all finite
discrete X iff every path in R is constant. So agreement on chains holds for discrete R and fails for R = ℝ.
Infinite or non-discrete X, homology in positive degrees and the naming question are not covered.
-/

namespace OMA.S_mo_299137_c2

/-- The topological `p`-simplex. -/
abbrev Simplex (p : ℕ) : Type := stdSimplex ℝ (Fin (p + 1))

/-- The vertex `i` of the `p`-simplex. -/
noncomputable def vertex (p : ℕ) (i : Fin (p + 1)) : Simplex p :=
  ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

/-- `a` and `b`, seen as 0-chains of `Sin(A)`, differ by the boundary of a 1-simplex of `A`. -/
def Homologous (A : Type) [AddCommGroup A] [TopologicalSpace A] (a b : A) : Prop :=
  ∃ s : C(Simplex 1, A), s (vertex 1 1) - s (vertex 1 0) = a - b

/-- The structure map `X → RX = (X → R)` for finite discrete `X`. -/
def unitMap (R X : Type) [CommRing R] [TopologicalSpace R] [TopologicalSpace X]
    [DiscreteTopology X] [DecidableEq X] : C(X, X → R) :=
  ⟨fun x => Pi.single x 1, continuous_of_discreteTopology⟩

/-- The comparison map `C_p(X;R) → Sin_p(RX)`, sending a singular simplex `σ` to `t ↦ [σ t]`. -/
noncomputable def comparison (R X : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace X] [DiscreteTopology X] [DecidableEq X] (p : ℕ) :
    (C(Simplex p, X) →₀ R) →ₗ[R] C(Simplex p, X → R) :=
  Finsupp.linearCombination R fun σ => (unitMap R X).comp σ

theorem main :
    (∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (a b : A),
      Homologous A a b ↔ Joined a b) ∧
    (∀ (R X : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      [Fintype X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
      (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [ContinuousSMul R M] (f : C(X, M)),
      ∃! F : (X → R) →L[R] M, ∀ x, F (unitMap R X x) = f x) ∧
    (∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R],
      (∀ (X : Type) [Fintype X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] (p : ℕ),
        Function.Bijective (comparison R X p)) ↔
      ∀ a b : R, Joined a b → a = b) := by sorry

end OMA.S_mo_299137_c2
