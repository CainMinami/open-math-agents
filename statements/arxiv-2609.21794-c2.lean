-- corrects: arxiv-2609.21794
import Mathlib

/-!
Shape optimisation of the first solenoidal Maxwell eigenvalue, https://arxiv.org/abs/2609.21794
Credit: @Harry-Jing

Source: A. Henrot, I. Mazari-Fouquer, Y. Privat, D. Stantejsky, arXiv:2609.21794 (2026). The paper studies the
minimisation of `J_Per(Ω) = Per(Ω) λ₁^Max(Ω)` over all nonempty bounded open convex sets `Ω ⊆ ℝ³`, with
`m_* := inf J_Per`. It calls the positivity of `m_*` the first question to be settled, and proves it (Theorem 1.2,
its first main result); it leaves open whether the infimum is attained.

What this edition states: the full Theorem 1.2 of the paper, `m_* > 0`, that is, one constant `c > 0` bounds
`Per(Ω) λ₁^Max(Ω)` from below for every nonempty bounded open convex `Ω ⊆ ℝ³`, whatever its shape (no collapse of a
minimising sequence to a plane domain or to a segment can bring the functional to `0`). This is a PARTIAL answer to
the minimisation problem of the paper. The result is due to the authors of the paper.

What is NOT covered: the existence or non-existence of an optimal shape (open in the paper, Conjecture 1.6), the
conjectured value `2 π j_{0,1}²` of the infimum, and the exclusion of smooth minimisers.

What the earlier statement got wrong: it only stated that a nonnegative concave function on `[0,1]` has integral at
least half of any of its values; no domain, perimeter or Maxwell eigenvalue occurred in it.

Conventions. Everything is over the reals, in `EuclideanSpace ℝ (Fin 3)`. `Per` is the De Giorgi perimeter, with
values in `[0,∞]`. `λ₁^Max` is the electric formulation (the definition in the paper): the infimum of
`∫_Ω |curl E|² / ∫_Ω |E|²` over the nonzero `E ∈ H₀(curl; Ω)` with `div E = 0` in the sense of distributions, where
`H₀(curl; Ω)` is the closure of the smooth compactly supported fields in the norm of `H(curl; Ω)`. An element of that
closure is given as a pair `(E, C)`: `C` is the `L²` limit of the curls, hence the distributional curl of `E`. The
infima are taken in `[0,∞]`, so an infimum over an empty family would be `∞`, not `0`.
-/

namespace OMA.S_arxiv_2609_21794_c2

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The partial derivative `∂ᵢ Fⱼ` at `x` of a vector field `F` on `ℝ³`. -/
noncomputable def pd (F : E3 → E3) (i j : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single i 1) j

/-- The classical curl of a (differentiable) vector field. -/
noncomputable def curl (F : E3 → E3) (x : E3) : E3 :=
  !₂[pd F 1 2 x - pd F 2 1 x, pd F 2 0 x - pd F 0 2 x, pd F 0 1 x - pd F 1 0 x]

/-- The classical divergence of a (differentiable) vector field. -/
noncomputable def divergence (F : E3 → E3) (x : E3) : ℝ :=
  pd F 0 0 x + pd F 1 1 x + pd F 2 2 x

/-- `F` is smooth with compact support contained in `Ω`, that is, `F ∈ C_c^∞(Ω; V)`. -/
def IsTest {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Ω : Set E3) (F : E3 → V) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ Ω

/-- The De Giorgi perimeter of `Ω`: the supremum of `∫_Ω div Φ` over the compactly supported `C¹` fields `Φ` on
`ℝ³` with `|Φ| ≤ 1` everywhere. -/
noncomputable def perimeter (Ω : Set E3) : ℝ≥0∞ :=
  ⨆ (Φ : E3 → E3) (_ : ContDiff ℝ 1 Φ) (_ : HasCompactSupport Φ) (_ : ∀ x, ‖Φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in Ω, divergence Φ x)

/-- `E ∈ H₀(curl; Ω)` with `curl E = C`: both fields are in `L²(Ω)`, and some sequence of smooth fields compactly
supported in `Ω` converges to `E` in `L²(Ω)` while its curls converge to `C` in `L²(Ω)`. -/
structure IsH0Curl (Ω : Set E3) (E C : E3 → E3) : Prop where
  /-- `E` is square integrable on `Ω`. -/
  memE : MemLp E 2 (volume.restrict Ω)
  /-- `C` is square integrable on `Ω`. -/
  memC : MemLp C 2 (volume.restrict Ω)
  /-- `E` is a limit of test fields in the norm of `H(curl; Ω)`, and `C` is the limit of their curls. -/
  approx : ∃ Ψ : ℕ → E3 → E3, (∀ n, IsTest Ω (Ψ n)) ∧
    Tendsto (fun n => ∫ x in Ω, ‖Ψ n x - E x‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in Ω, ‖curl (Ψ n) x - C x‖ ^ 2) atTop (𝓝 0)

/-- `div E = 0` in `Ω` in the sense of distributions: `∫_Ω E · ∇φ = 0` for every `φ ∈ C_c^∞(Ω)`. -/
def IsDivFree (Ω : Set E3) (E : E3 → E3) : Prop :=
  ∀ φ : E3 → ℝ, IsTest Ω φ → ∫ x in Ω, fderiv ℝ φ x (E x) = 0

/-- The first solenoidal Maxwell eigenvalue (electric formulation): the infimum of the Rayleigh quotients
`∫_Ω |curl E|² / ∫_Ω |E|²` over the nonzero divergence free fields `E ∈ H₀(curl; Ω)`. -/
noncomputable def lambdaMax (Ω : Set E3) : ℝ≥0∞ :=
  ⨅ (E : E3 → E3) (C : E3 → E3) (_ : IsH0Curl Ω E C) (_ : IsDivFree Ω E) (_ : 0 < ∫ x in Ω, ‖E x‖ ^ 2),
    ENNReal.ofReal ((∫ x in Ω, ‖C x‖ ^ 2) / (∫ x in Ω, ‖E x‖ ^ 2))

/-- The class of admissible shapes: nonempty, bounded, open and convex subsets of `ℝ³`. -/
def convexShapes : Set (Set E3) :=
  {Ω | Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsOpen Ω ∧ Convex ℝ Ω}

/-- `m_*`, the infimum of `J_Per(Ω) = Per(Ω) λ₁^Max(Ω)` over the admissible shapes. -/
noncomputable def mStar : ℝ≥0∞ :=
  ⨅ Ω ∈ convexShapes, perimeter Ω * lambdaMax Ω

theorem main : 0 < mStar := by sorry

end OMA.S_arxiv_2609_21794_c2
