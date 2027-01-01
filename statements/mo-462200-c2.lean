-- corrects: mo-462200
import Mathlib

/-!
MathOverflow 462200 (Adrien Boulanger), parent formalization by @MattGaiser.
Both phases use 2π so the stationary condition at q is p = g'(q).
The packet has unit L² norm and dsq is squared Euclidean distance to the full graph.
-/

noncomputable section

namespace OMA.S_mo_462200_c2

def decay (f : ℝ → ℝ) : Prop :=
  ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, |f x| ≤ A * Real.exp (-a * |x|)

def dsq (g : Polynomial ℝ) (q p : ℝ) : ℝ :=
  sInf (Set.range fun x : ℝ => (q-x)^2 + (p - g.derivative.eval x)^2)

def coeff (h : ℝ) : ℝ := Real.sqrt (Real.sqrt (2/h))

def packet (q p h y : ℝ) : ℂ :=
  (coeff h : ℂ) * Complex.exp (2 * Complex.I * Real.pi * p * y / h) *
    Complex.exp ((-Real.pi * (y-q)^2 / h : ℝ) : ℂ)

def state (f : ℝ → ℝ) (g : Polynomial ℝ) (h y : ℝ) : ℂ :=
  (f y : ℂ) * Complex.exp (2 * Complex.I * Real.pi * g.eval y / h)

def overlap (f : ℝ → ℝ) (g : Polynomial ℝ) (q p h : ℝ) : ℂ :=
  ∫ y : ℝ, star (packet q p h y) * state f g h y

theorem main : ∀ (f : ℝ → ℝ) (g : Polynomial ℝ),
    ContDiff ℝ ⊤ f → decay f →
    ∃ (F : ℝ → ℝ) (C₁ C₂ : ℝ), decay F ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ q p h : ℝ, 0 < h → h ≤ 1 →
        ‖overlap f g q p h‖ ≤ F q / h ^ C₁ * Real.exp (-C₂ * dsq g q p / h) := by
  sorry


end OMA.S_mo_462200_c2
