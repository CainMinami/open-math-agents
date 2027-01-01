-- corrects: mo-181934
import Mathlib

/-!
MathOverflow 181934, after gerw and Michael Renardy.
A counterexample on the smooth bounded domain (0,1) suffices.
Use the absolutely continuous representative model of H¹(0,1):
(a,p) represents x ↦ a - ∫ t in x..1, p t. Thus a is the right
trace and p the weak derivative. The product norm is an equivalent
Sobolev norm. The two-point boundary dual is ℝ × ℝ, so testing the
normal trace at the right endpoint alone detects discontinuity.
-/
noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace OMA.S_mo_181934_c2

def μ : Measure ℝ := volume.restrict (Ioc 0 1)

abbrev H1 := ℝ × Lp ℝ 2 μ

def liftSmooth (f : ℝ → ℝ) (h : MemLp (deriv f) 2 μ) : H1 :=
  (f 1, h.toLp (deriv f))

def green (u : H1) (L : H1 →L[ℝ] ℝ) (v : H1) : ℝ :=
  L v + ⟪u.2, v.2⟫_ℝ

def extendsLaplacian (u : H1) (L : H1 →L[ℝ] ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 1 → ∀ h : MemLp (deriv φ) 2 μ,
      L (liftSmooth φ h) = -⟪u.2, (liftSmooth φ h).2⟫_ℝ

theorem main :
    (∀ u : H1, ∃ L M : H1 →L[ℝ] ℝ,
      extendsLaplacian u L ∧ extendsLaplacian u M ∧
      (∀ v, green u L v = 0) ∧ (∀ v, green u M v = v.1)) ∧
    ¬ ∃ N : H1 → ℝ, Continuous N ∧
      ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ h : MemLp (deriv f) 2 μ,
        N (liftSmooth f h) = deriv f 1 := by sorry

end OMA.S_mo_181934_c2
