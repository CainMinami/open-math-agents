-- corrects: mo-260502-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/260502

This edition corrects mo-260502-c2 in two ways. First, mo-260502-c2 only
addressed the rational-function majorant case, whereas the source asks more
generally for a Fourier-coefficient criterion characterizing local boundedness
away from finitely many points together with growth control at exceptional
points (such as rational, reciprocal, or logarithmic majorants). Second,
mo-260502-c2 re-encoded the pointwise bound via an almost-everywhere convergent
subsequence of Fourier partial sums rather than giving a substantive algebraic
condition on the Fourier coefficients.

For any nonnegative L² function f on [0, 1] with Fourier coefficients c, this
statement characterizes all three properties via Hermitian Toeplitz
positive-semidefiniteness inequalities on c:
1. General prescribed growth bound: for any measurable majorant g : ℝ → ℝ,
   f ≤ g a.e. on [0, 1] iff the Toeplitz form of (w₁^ * c - w₀^) is
   nonpositive, where w₁(x) = 1 / (1 + |g(x)|) and w₀(x) = g(x) / (1 + |g(x)|).
2. Local essential boundedness away from finitely many points: f is locally
   essentially bounded at every point of [0, 1] outside a finite set iff there
   exists a continuous nonnegative weight w on [0, 1] with finitely many zeros
   and M ≥ 0 such that the Toeplitz form of (w^ * c) is bounded above by M.
3. Rational majorant: f is bounded a.e. on [0, 1] by a rational function iff
   there exist a nonzero finite vector b and M ≥ 0 such that the finitely
   filtered Toeplitz form of finiteFilter b c is bounded above by M.

The proof reuses the L²-to-UnitAddCircle identification setup from
mo-260502-c2.
-/

namespace OMA.S_mo_260502_c3

open MeasureTheory Filter Set
open scoped Topology

/-- Convolution of two Fourier coefficient sequences on ℤ. -/
noncomputable def coeffConv (a b : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑' n : ℤ, a (m - n) * b n

/-- Finite-stencil autocorrelation filter of a coefficient sequence c by a
finite vector b, corresponding to multiplication by |∑ b_r e^{2πi r x}|². -/
def finiteFilter {d : ℕ} (b : Fin (d + 1) → ℂ) (c : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ r : Fin (d + 1), ∑ s : Fin (d + 1),
    b r * star (b s) * c (m - ((r.val : ℤ) - (s.val : ℤ)))

/-- Upper Toeplitz form bound: for every N, the Hermitian Toeplitz matrix
(M δ_{j,k} - a(j - k))_{0 ≤ j, k ≤ N} is positive semidefinite. -/
def toeplitzBounded (a : ℤ → ℂ) (M : ℝ) : Prop :=
  ∀ (N : ℕ) (v : Fin (N + 1) → ℂ),
    (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
      a ((j.val : ℤ) - (k.val : ℤ)) * star (v j) * v k).re ≤
      M * ∑ k : Fin (N + 1), ‖v k‖ ^ 2

/-- f is locally essentially bounded at x within [0, 1]. -/
def LocallyEssBoundedAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ,
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), |t - x| < δ → |f t| ≤ M

/-- f is locally essentially bounded at every point of [0, 1] outside a finite
exceptional set. -/
def LocallyEssBoundedExceptFinite (f : ℝ → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ x ∈ Icc (0 : ℝ) 1 \ S, LocallyEssBoundedAt f x

theorem main :
    ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ f x) →
      let c : ℤ → ℂ :=
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun x => (f x : ℂ))
      (∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)) →
        ((∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ g x) ↔
          toeplitzBounded
            (fun m =>
              coeffConv
                (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                  (fun x => ((1 / (1 + |g x|) : ℝ) : ℂ)))
                c m -
              fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                (fun x => ((g x / (1 + |g x|) : ℝ) : ℂ)) m)
            0)) ∧
      (LocallyEssBoundedExceptFinite f ↔
        ∃ w : ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x) ∧
          {x ∈ Icc (0 : ℝ) 1 | w x = 0}.Finite ∧
          ∃ M : ℝ, 0 ≤ M ∧
            toeplitzBounded
              (coeffConv
                (fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
                  (fun x => (w x : ℂ)))
                c)
              M) ∧
      ((∃ p q : Polynomial ℝ, q ≠ 0 ∧
          ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), f x ≤ p.eval x / q.eval x) ↔
        ∃ (d : ℕ) (b : Fin (d + 1) → ℂ) (M : ℝ),
          b ≠ 0 ∧ 0 ≤ M ∧ toeplitzBounded (finiteFilter b c) M) := by
  sorry

end OMA.S_mo_260502_c3
