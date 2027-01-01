-- corrects: arxiv-2205.12582
import Mathlib

open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

/-!
# Hyperbolic Michael–Simon inequality for mean curvature

Cui and Zhao, *Locally constrained flows and Michael–Simon type
inequalities in hyperbolic space*, arXiv:2205.12582v5, Conjecture 1.8
(equation (1.5)). This is also the k = 1 inequality in Conjecture 1.9.

In the upper half-space the pole p can be any point at height one,
equivalently translating horizontal coordinates so that p is the origin
at unit height. Only the tangential differential of the restriction
of f is used. The normal component of the product gradient is f times
the support function, in agreement with (1.6).
-/

namespace OMA.S_arxiv_2205_12582_c2

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def height {n : ℕ} (x : Ambient n) : ℝ := x (Fin.last n)

/-- An oriented compact hypersurface in the upper half-space model.
Locally the smooth defining function has nonzero differential.
The second defining function cuts out the boundary transversely. -/
structure Surface (n : ℕ) where
  neighborhood : Set (Ambient n)
  open_neighborhood : IsOpen neighborhood
  positive_height : ∀ x ∈ neighborhood, 0 < height (n := n) x
  level : Ambient n → ℝ
  cut : Ambient n → ℝ
  smooth_level : ContDiffOn ℝ ⊤ level neighborhood
  smooth_cut : ContDiffOn ℝ ⊤ cut neighborhood
  regular_level : ∀ x ∈ neighborhood, level x = 0 → gradient level x ≠ 0
  regular_boundary : ∀ x ∈ neighborhood, level x = 0 → cut x = 0 →
    ∃ v, fderiv ℝ level x v = 0 ∧ fderiv ℝ cut x v ≠ 0
  compact_surface : IsCompact {x ∈ neighborhood | level x = 0 ∧ 0 ≤ cut x}

def carrier {n : ℕ} (M : Surface n) : Set (Ambient n) :=
  {x ∈ M.neighborhood | M.level x = 0 ∧ 0 ≤ M.cut x}

def boundary {n : ℕ} (M : Surface n) : Set (Ambient n) :=
  {x ∈ M.neighborhood | M.level x = 0 ∧ M.cut x = 0}

def normal {n : ℕ} (M : Surface n) (x : Ambient n) : Ambient n :=
  ‖gradient M.level x‖⁻¹ • gradient M.level x

def basis {n : ℕ} (i : Fin (n + 1)) : Ambient n :=
  EuclideanSpace.single i 1

/-- Normalized mean curvature for the metric `y⁻² ds²`. The normalized
Euclidean divergence of the unit normal gives the Euclidean term. -/
def mean {n : ℕ} (M : Surface n) (x : Ambient n) : ℝ :=
  height (n := n) x *
      ((∑ i, (fderiv ℝ (normal M) x (basis (n := n) i)) i) / n) -
    height (n := n) (normal M x)

def radial {n : ℕ} (p x : Ambient n) : ℝ :=
  1 + ‖x - p‖ ^ 2 / (2 * height (n := n) x)

def tangentGradSize {n : ℕ} (M : Surface n) (f : Ambient n → ℝ) (x : Ambient n) : ℝ :=
  height (n := n) x * ‖gradient f x - ⟪gradient f x, normal M x⟫ • normal M x‖

def support {n : ℕ} (M : Surface n) (p x : Ambient n) : ℝ :=
  ⟪x - p, normal M x⟫ - (radial p x - 1) * height (n := n) (normal M x)

def lhs {n : ℕ} (M : Surface n) (p : Ambient n) (f : Ambient n → ℝ) : ℝ :=
  (∫ x in carrier M, (radial p x * Real.sqrt ((f x)^2 * (mean M x)^2 +
    (tangentGradSize M f x)^2) - f x * support M p x) *
    (height (n := n) x)⁻¹ ^ n ∂μHE[n]) +
  ∫ x in boundary M, f x * (height (n := n) x)⁻¹ ^ (n - 1) ∂μHE[n - 1]

def Conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C > (0 : ℝ), ∀ p : Ambient n, height (n := n) p = 1 → ∀ (M : Surface n) (f : Ambient n → ℝ),
    ContDiffOn ℝ ⊤ f M.neighborhood → (∀ x ∈ carrier M, 0 < f x) →
    C * (∫ x in carrier M, (f x) ^ ((n : ℝ) / ((n : ℝ) - 1)) * (height (n := n) x)⁻¹ ^ n ∂μHE[n]) ^
      (((n : ℝ) - 1) / (n : ℝ)) ≤ lhs M p f

theorem main : Conjecture := by
  sorry

end OMA.S_arxiv_2205_12582_c2

