-- corrects: mo-417438
import Mathlib

/-!
Pointwise convergence of trigonometric series, https://mathoverflow.net/questions/417438
Credit: @pankajarm

Upper bounds for the complexity of the three sets of the question, with convergence of the symmetric partial sums
`∑_{|n| ≤ N} c_n e_n(x)` at every point `x` of the circle `ℝ / Tℤ`. Proved: the spaces used are Polish; (1) the set of
null sequences `(c_n)` whose trigonometric series converges everywhere is coanalytic; (2) the set of continuous
functions with a trigonometric expansion is the projection of a coanalytic set, so it is `Σ¹₂`; (3) the set of `f ∈ L²`
whose Fourier series converges everywhere is coanalytic. This is a partial answer: these are upper bounds only. The
lower bounds (completeness) are not covered, and neither is the sharper bound for (2) that one expects from the
uniqueness theorem of Cantor.
-/

namespace OMA.S_mo_417438_c2

open MeasureTheory Filter Topology

/-- Coanalytic (`Π¹₁`) sets: complements of analytic sets. -/
def Coanalytic {X : Type} [TopologicalSpace X] (s : Set X) : Prop := AnalyticSet sᶜ

variable {T : ℝ}

/-- The symmetric partial sum `∑_{|n| ≤ N} c_n e_n(x)`, with `e_n(x) = exp(2πinx/T)`. -/
noncomputable def partialSum (c : ℤ → ℂ) (x : AddCircle T) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * fourier n x

/-- The trigonometric series with coefficients `c` converges at every point. -/
def ConvergesEverywhere (T : ℝ) (c : ℤ → ℂ) : Prop :=
  ∀ x : AddCircle T, ∃ l : ℂ, Tendsto (partialSum c x) atTop (𝓝 l)

/-- `f` has a trigonometric expansion: some trigonometric series converges to `f` at every point. -/
def HasExpansion (f : C(AddCircle T, ℂ)) : Prop :=
  ∃ c : ℤ → ℂ, ∀ x : AddCircle T, Tendsto (partialSum c x) atTop (𝓝 (f x))

theorem main : ∀ (T : ℝ) [Fact (0 < T)],
    (PolishSpace (ZeroAtInftyContinuousMap ℤ ℂ) ∧ PolishSpace C(AddCircle T, ℂ) ∧
      PolishSpace (Lp ℂ 2 (@AddCircle.haarAddCircle T _))) ∧
    Coanalytic {c : ZeroAtInftyContinuousMap ℤ ℂ | ConvergesEverywhere T c} ∧
    (∃ A : Set (C(AddCircle T, ℂ) × (ℤ → ℂ)), Coanalytic A ∧
      {f : C(AddCircle T, ℂ) | HasExpansion f} = Prod.fst '' A) ∧
    Coanalytic {f : Lp ℂ 2 (@AddCircle.haarAddCircle T _) | ConvergesEverywhere T (fourierCoeff f)} := by sorry

end OMA.S_mo_417438_c2
