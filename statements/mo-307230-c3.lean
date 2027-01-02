-- corrects: mo-307230-c2
import Mathlib

/-!
# Dirichlet metric projection and the weak p-Laplace equation

Source https://mathoverflow.net/questions/307230

The projection minimizes the gradient Lᵖ distance. The proposed preservation
of the weak equation is false, even for the constant datum 1 asked about in
the question. The universal claims here range over finite-dimensional
Euclidean spaces and both open and p-quasi-open subsets. The zero-trace
condition uses Sobolev capacity, including on sets of volume zero.

A Sobolev function is represented by a function and its distributional
gradient. Null sets and quasi-open sets use the full W¹ᵖ capacity on the
ambient space. For zero trace we use the quasi-continuous representative
vanishing quasi-everywhere on the complement. We record the accompanying
almost-everywhere support conditions on the function and gradient (the
gradient vanishes almost everywhere on the zero set of the function).

A vector field in Lᑫ represents the datum by pairing with the gradient.
On a bounded open set this represents the full Dirichlet dual by the
Poincaré inequality, Hahn–Banach and Lᵖ duality. The same field paired with
zero extensions of the tests gives the restriction of the datum.
-/

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace OMA.S_mo_307230_c3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasureSpace E] [BorelSpace E]

def Sobolev (p : ℝ) (u : E → ℝ) (G : E → E) : Prop :=
  MemLp u (ENNReal.ofReal p) volume ∧ MemLp G (ENNReal.ofReal p) volume ∧
  ∀ (φ : E → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → ∀ e : E,
    (∫ x, u x * fderiv ℝ φ x e) = -(∫ x, ⟪G x, e⟫ * φ x)

noncomputable def capacity (p : ℝ) (A : Set E) : ℝ≥0∞ :=
  ⨅ (U : Set E) (_ : IsOpen U) (_ : A ⊆ U)
    (u : E → ℝ) (G : E → E) (_ : Sobolev p u G)
    (_ : ∀ᵐ x ∂volume, x ∈ U → 1 ≤ u x),
    (∫⁻ x, ‖u x‖ₑ ^ p) + (∫⁻ x, ‖G x‖ₑ ^ p)

def QuasiOpen (p : ℝ) (A : Set E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set E, IsOpen U ∧ capacity p U < ε ∧ IsOpen (A ∪ U)

def QuasiContinuous (p : ℝ) (u : E → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Set E, IsOpen U ∧ capacity p U < ε ∧ ContinuousOn u Uᶜ

def ZeroTrace (p : ℝ) (A : Set E) (u : E → ℝ) (G : E → E) : Prop :=
  Sobolev p u G ∧ QuasiContinuous p u ∧
  capacity p {x | x ∉ A ∧ u x ≠ 0} = 0 ∧
  (∀ᵐ x ∂volume, x ∉ A → u x = 0) ∧ (∀ᵐ x ∂volume, x ∉ A → G x = 0)

noncomputable def flux (p : ℝ) (a : E) : E := ‖a‖ ^ (p - 2) • a

def WeakSolution (p : ℝ) (A : Set E) (g : E → E) (u : E → ℝ) (G : E → E) : Prop :=
  ZeroTrace p A u G ∧ ∀ z Z, ZeroTrace p A z Z →
    (∫ x, ⟪flux p (G x), Z x⟫) = ∫ x, ⟪g x, Z x⟫

def IsProjection (p : ℝ) (A : Set E) (G : E → E) (v : E → ℝ) (V : E → E) : Prop :=
  ZeroTrace p A v V ∧ ∀ w W, ZeroTrace p A w W →
    (∫ x, ‖G x - V x‖ ^ p) ≤ ∫ x, ‖G x - W x‖ ^ p

def IsOne (p : ℝ) (D : Set E) (g : E → E) : Prop :=
  ∀ z Z, ZeroTrace p D z Z → (∫ x, ⟪g x, Z x⟫) = ∫ x, z x

/-- The flag selects whether the data are required to represent the constant one. -/
def Preserves (constantOne : Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (D Ω : Set E), IsOpen D → Bornology.IsBounded D → Ω ⊆ D →
    ∀ p : ℝ, 1 < p → IsOpen Ω ∨ QuasiOpen p Ω →
    ∀ (g : E → E) (u v : E → ℝ) (G V : E → E),
      MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
      (constantOne → IsOne p D g) →
      WeakSolution p D g u G → IsProjection p Ω G v V → WeakSolution p Ω g v V

theorem main : ¬ Preserves False ∧ ¬ Preserves True := by sorry

end OMA.S_mo_307230_c3
