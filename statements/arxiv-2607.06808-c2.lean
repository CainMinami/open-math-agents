-- corrects: arxiv-2607.06808
import Mathlib

/-!
Talagrand compacta, 2DCP, and pointwise quotients
Source: https://arxiv.org/abs/2607.06808 (Tomasz Kania, Jerzy Kąkol)
Credit: @pankajarm
Partial answer: the question is settled for quotients by closed ideals, that is, by closed subspaces Z of C_p(X)
closed under multiplication by C(X) (up to isomorphism these are the restriction maps to closed subsets of X). For
every compact Hausdorff space X, C_p(X) has an infinite-dimensional metrisable quotient by a closed ideal if and only
if X has a non-trivial convergent sequence. The Talagrand-type space T of the paper has no non-trivial convergent
sequence, so C_p(T) has no such quotient: an infinite-dimensional metrisable quotient of C_p(T), if there is one,
must come from a closed subspace that is not an ideal. Quotients by other closed subspaces are not covered, and the
question for them stays open here. The space T itself is not constructed in Lean. No set-theoretic axiom is used.
-/

namespace OMA.S_arxiv_2607_06808_c2

open Filter Topology TopologicalSpace

/-- `C_p(X)`: continuous real functions, with the topology of pointwise convergence (that of `X → ℝ`) -/
def Cp (X : Type) [TopologicalSpace X] : Submodule ℝ (X → ℝ) where
  carrier := {f | Continuous f}
  add_mem' := fun hf hg => Continuous.add hf hg
  zero_mem' := continuous_const
  smul_mem' := fun c _ hf => Continuous.const_smul hf c

/-- `Z` is a closed ideal of `C_p(X)` -/
def IsClosedIdeal {X : Type} [TopologicalSpace X] (Z : Submodule ℝ (Cp X)) : Prop :=
  IsClosed (Z : Set (Cp X)) ∧
    ∀ f ∈ Z, ∀ g h : Cp X, (∀ x, h.1 x = g.1 x * f.1 x) → h ∈ Z

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    (∃ Z : Submodule ℝ (Cp X), IsClosedIdeal Z ∧ MetrizableSpace (Cp X ⧸ Z) ∧
      ¬ FiniteDimensional ℝ (Cp X ⧸ Z)) ↔
    ∃ (u : ℕ → X) (x : X), Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by sorry

end OMA.S_arxiv_2607_06808_c2
