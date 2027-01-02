-- corrects: mo-238590-c2
import Mathlib

/-!
MathOverflow 238590 (https://mathoverflow.net/questions/238590):
Eigenvalues of approximations to Hilbert-Schmidt product-convolution operators
T A = g (h * A) on L²(ℝ²), where g and h are bounded C^∞ functions, h = ∑_m h_m,
and T_n uses the truncation h_n = ∑_{m ≤ n} h_m.

This edition builds on the L²(ℝ²) product-convolution setup and upper resolvent
bound of mo-238590-c2, and fixes the following mathematical gaps:
1. SmoothBounded now specifies genuine C^∞ smoothness (`ContDiff ℝ (⊤ : ℕ∞)`)
   rather than real-analyticity (`⊤ : WithTop ℕ∞`).
2. The positive resolvent bounds isolate T alone (removing the max with the
   approximant's resolvent in mo-238590-c2, which did not force convergence as
   ‖T - S n‖ → 0), yielding forced convergence of the maximal eigenvalue modulus
   and, when T has a unique maximal-modulus eigenvalue, of the complex maximal
   eigenvalue itself with no tie-free hypothesis on S n.
3. The theorem proves the L² truncation bound ‖T - S n‖ ≤ ‖g‖_{L²} ‖h - h_n‖_{L²},
   and for general compact normal (hence self-adjoint) operators on L²(ℝ²) it
   proves the linear Lipschitz bound |‖z‖ - ‖w‖| ≤ ‖T - S‖ (stated for general
   compact normal operators rather than Hilbert-Schmidt product-convolution
   operators on ℝ², since a normal Hilbert-Schmidt product-convolution operator
   on ℝ² is necessarily zero).
4. Without normality, the theorem exhibits genuine bounded C^∞ Hilbert-Schmidt
   product-convolution operators on L²(ℝ²) with unique nonzero maximal eigenvalues
   showing that no uniform Holder (hence no Lipschitz) bound in ‖T - S n‖ or
   ‖h - h_n‖_{L²} holds for any exponent α > 0.
-/

namespace OMA.S_mo_238590_c3

open MeasureTheory Filter Topology

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev H := Lp ℂ 2 (volume : Measure Plane)
abbrev Op := H →L[ℂ] H

/-- Bounded C^∞ function on ℝ². -/
def SmoothBounded (f : Plane → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Hilbert-Schmidt integral kernel and its compact product-convolution operator on L²(ℝ²). -/
def ProductConvolution (g h : Plane → ℂ) (T : Op) : Prop :=
  MemLp (fun p : Plane × Plane => g p.1 * h (p.1 - p.2)) 2 volume ∧
  IsCompactOperator T ∧
  ∀ A : H, ∀ᵐ x ∂volume, T A x = g x * ∫ y, h (x - y) * A y

/-- z is a maximal-modulus eigenvalue of T. -/
def Leading (T : Op) (z : ℂ) : Prop :=
  Module.End.HasEigenvalue T.toLinearMap z ∧
  ∀ w : ℂ, Module.End.HasEigenvalue T.toLinearMap w → ‖w‖ ≤ ‖z‖

/-- Kernel series truncation h_n = ∑_{m ≤ n} a_m. -/
def truncation (a : ℕ → Plane → ℂ) (n : ℕ) (x : Plane) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), a m x

/-- Supremum of the resolvent norm of T on a subset of ℂ. -/
def resolventPeak (T : Op) (s : Set ℂ) : ℝ :=
  sSup ((fun u : ℂ => ‖resolvent T u‖) '' s)

/-- Exterior annulus bounded by ‖T‖ + 1 at distance ε beyond ‖z‖. -/
def outerRegion (T : Op) (z : ℂ) (ε : ℝ) : Set ℂ :=
  Metric.closedBall (0 : ℂ) (‖T‖ + 1) ∩ {u : ℂ | ‖z‖ + ε ≤ ‖u‖}

/-- Complete spectral perturbation characterization for product-convolution
truncations on L²(ℝ²): (1) L² operator-norm error bound, resolvent bounds
isolating T, and forced convergence of maximal eigenvalues; (2) the linear
Lipschitz bound for general compact normal operators on L²(ℝ²); (3)
counterexamples in the bounded C^∞ Hilbert-Schmidt product-convolution class
ruling out any uniform Holder bound. -/
theorem main :
    (∀ (g h : Plane → ℂ) (a : ℕ → Plane → ℂ) (T : Op) (S : ℕ → Op),
      SmoothBounded g → SmoothBounded h →
      (∀ x, HasSum (fun m => a m x) (h x)) →
      ProductConvolution g h T →
      (∀ n, ProductConvolution g (truncation a n) (S n)) →
      (∀ n, MemLp g 2 volume → MemLp (fun x => h x - truncation a n x) 2 volume →
        ‖T - S n‖ ≤ (eLpNorm g 2 volume).toReal *
          (eLpNorm (fun x => h x - truncation a n x) 2 volume).toReal) ∧
      (∀ z : ℂ, Leading T z → ∀ ε : ℝ, 0 < ε →
        (∀ n w, Leading (S n) w → ‖T - S n‖ ≤ 1 →
          resolventPeak T (outerRegion T z ε) * ‖T - S n‖ < 1 → ‖w‖ < ‖z‖ + ε) ∧
        (z ≠ 0 →
          (∃ r ∈ Set.Ioo 0 (min ε ‖z‖), Metric.sphere z r ⊆ resolventSet ℂ T) ∧
          ∀ r ∈ Set.Ioo 0 (min ε ‖z‖), Metric.sphere z r ⊆ resolventSet ℂ T →
            ∀ n w, Leading (S n) w →
              2 * resolventPeak T (Metric.sphere z r) * ‖T - S n‖ < 1 →
              ‖z‖ - r < ‖w‖) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ n w, Leading (S n) w → ‖T - S n‖ < δ →
          |‖z‖ - ‖w‖| < ε) ∧
        ((∀ u : ℂ, Leading T u → u = z) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ n w, Leading (S n) w → ‖T - S n‖ < δ →
            ‖z - w‖ < ε))) ∧
    (∀ (T S : Op) (z w : ℂ),
      IsCompactOperator T → IsCompactOperator S →
      IsStarNormal T → IsStarNormal S →
      Leading T z → Leading S w → |‖z‖ - ‖w‖| ≤ ‖T - S‖) ∧
    (∀ α C : ℝ, 0 < α → 0 < C →
      ∃ (g h : Plane → ℂ) (a : ℕ → Plane → ℂ) (T : Op) (S : ℕ → Op) (z : ℂ) (w : ℕ → ℂ),
        SmoothBounded g ∧ SmoothBounded h ∧ (∀ m, SmoothBounded (a m)) ∧
        MemLp g 2 volume ∧ MemLp h 2 volume ∧
        (∀ n, MemLp (fun x => h x - truncation a n x) 2 volume) ∧
        (∀ x, HasSum (fun m => a m x) (h x)) ∧
        ProductConvolution g h T ∧ (∀ n, ProductConvolution g (truncation a n) (S n)) ∧
        Leading T z ∧ (∀ u : ℂ, Leading T u → u = z) ∧ z ≠ 0 ∧
        (∀ n, Leading (S n) (w n) ∧ ∀ u : ℂ, Leading (S n) u → u = w n) ∧
        Tendsto (fun n => ‖T - S n‖) atTop (𝓝 0) ∧
        Tendsto (fun n => (eLpNorm (fun x => h x - truncation a n x) 2 volume).toReal)
          atTop (𝓝 0) ∧
        ∃ n : ℕ, 0 < ‖T - S n‖ ∧
          C * ‖T - S n‖ ^ α < |‖z‖ - ‖w n‖| ∧
          C * ‖T - S n‖ ^ α < ‖z - w n‖ ∧
          C * (eLpNorm (fun x => h x - truncation a n x) 2 volume).toReal ^ α < ‖z - w n‖) := by
  sorry

end
end OMA.S_mo_238590_c3
