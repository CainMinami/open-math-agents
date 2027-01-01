-- corrects: mo-323076
import Mathlib

/-!
MathOverflow 323076. A sufficient geometric criterion for the fixed-horizon,
free-terminal-state Bolza problem. The lifted bracket is a constant multiple
of the lifted control field plus a strictly positive vertical field.
We assume regular needle variations and solvability of the linear adjoint
equation, without assuming a Hamiltonian minimum condition.
-/
namespace OMA.S_mo_323076_c2

open Set MeasureTheory Filter
open scoped Topology
noncomputable section

structure Data (E : Type) where
  f : E → E
  g : E → E
  L : E → ℝ
  M : E → ℝ
  ell : E → ℝ
  initial : E
  T : ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (D : Data E)

def running (x : ℝ → E) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..D.T, D.L (x t) + u t * D.M (x t)

def cost (x : ℝ → E) (u : ℝ → ℝ) : ℝ :=
  running D x u + D.ell (x D.T)

def feasible (x : ℝ → E) (u : ℝ → ℝ) : Prop :=
  x 0 = D.initial ∧ AbsolutelyContinuousOnInterval x 0 D.T ∧
  Measurable u ∧ IntervalIntegrable (fun t => D.L (x t) + u t * D.M (x t)) volume 0 D.T ∧
  ∀ᵐ t, t ∈ Icc 0 D.T → u t ∈ Icc 0 1 ∧
    HasDerivAt x (D.f (x t) + u t • D.g (x t)) t

def A (z : E) (v : ℝ) (h : E) : E :=
  fderiv ℝ D.f z h + v • fderiv ℝ D.g z h

def B (z : E) (v : ℝ) (h : E) : ℝ :=
  fderiv ℝ D.L z h + v * fderiv ℝ D.M z h

def geometric (a : ℝ) : Prop :=
  ∀ z, fderiv ℝ D.g z (D.f z) - fderiv ℝ D.f z (D.g z) = a • D.g z ∧
    a * D.M z < fderiv ℝ D.M z (D.f z) - fderiv ℝ D.L z (D.g z)

def needle (u : ℝ → ℝ) (t w ε s : ℝ) : ℝ :=
  if s ∈ Ico t (t + ε) then w else u s

variable (x : ℝ → E) (u : ℝ → ℝ) (p : ℝ → E →L[ℝ] ℝ)

def phi (t : ℝ) : ℝ := p t (D.g (x t)) + D.M (x t)

def adjoint : Prop :=
  AbsolutelyContinuousOnInterval p 0 D.T ∧
  AbsolutelyContinuousOnInterval (phi D x p) 0 D.T ∧
  p D.T = fderiv ℝ D.ell (x D.T) ∧
  ∀ᵐ t, t ∈ Icc 0 D.T → ∃ dp : E →L[ℝ] ℝ, HasDerivAt p dp t ∧
    ∀ h, dp h = -p t (A D (x t) (u t) h) - B D (x t) (u t) h

/-- First variations of the endpoint and accumulated running cost under
a short replacement of u by w. Y and q solve the forward variational system. -/
def regular : Prop :=
  ∀ᵐ t, t ∈ Icc 0 D.T → ∀ w ∈ Icc (0 : ℝ) 1,
    ∃ (X : ℝ → ℝ → E) (Y : ℝ → E) (q : ℝ → ℝ),
      X 0 = x ∧ (∀ᶠ ε in 𝓝[≥] (0 : ℝ), feasible D (X ε) (needle u t w ε)) ∧
      HasDerivWithinAt (fun ε => X ε D.T) (Y D.T) (Ici 0) 0 ∧
      HasDerivWithinAt (fun ε => running D (X ε) (needle u t w ε)) (q D.T) (Ici 0) 0 ∧
      Y t = (w - u t) • D.g (x t) ∧ q t = (w - u t) * D.M (x t) ∧
      AbsolutelyContinuousOnInterval Y t D.T ∧ AbsolutelyContinuousOnInterval q t D.T ∧
      AbsolutelyContinuousOnInterval (fun s => p s (Y s)) t D.T ∧
      ∀ᵐ s, s ∈ Icc t D.T →
        HasDerivAt Y (A D (x s) (u s) (Y s)) s ∧
        HasDerivAt q (B D (x s) (u s) (Y s)) s

theorem main :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (P : Data F) (a : ℝ) (y : ℝ → F) (v : ℝ → ℝ) (r : ℝ → F →L[ℝ] ℝ),
      0 < P.T → ContDiff ℝ 1 P.f → ContDiff ℝ 1 P.g → ContDiff ℝ 1 P.L →
      ContDiff ℝ 1 P.M → ContDiff ℝ 1 P.ell → geometric P a →
      feasible P y v → (∀ z w, feasible P z w → cost P y v ≤ cost P z w) →
      adjoint P y v r → regular P y v r →
      (∀ s ∈ Icc 0 P.T, ∀ t ∈ Icc 0 P.T,
        phi P y r s = 0 → phi P y r t = 0 → s = t) ∧
      ∃ τ ∈ Icc 0 P.T, ∀ᵐ t, t ∈ Icc 0 P.T →
        v t = if t < τ then 1 else 0 := by sorry

end
end OMA.S_mo_323076_c2
