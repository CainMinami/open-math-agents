-- corrects: mo-238796
import Mathlib

/-!
# When does a function have a Dirichlet series?
https://mathoverflow.net/questions/238796

We ask for ordinary convergence on some open right half-plane. The boundary
may change between the two sides of the criterion. The term at zero is zero
by Mathlib's convention, so the first genuine denominator is 1.

The product topology in the criterion means approximation to arbitrary
precision on any finite set of complex points. Each test may use a different
polynomial, subject only to the same polynomial growth bound on coefficients.
No compatibility between these finite fits is assumed.
-/

namespace OMA.S_mo_238796_c2
open Filter Topology LSeries
open scoped ArithmeticFunction.Moebius

def Expands (f : ℂ → ℂ) : Prop :=
  ∃ (σ : ℝ) (a : ℕ → ℂ), ∀ s : ℂ, σ < s.re →
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term a s n) atTop (𝓝 (f s))

def Approximable (f : ℂ → ℂ) : Prop :=
  ∃ (k C : ℝ), 0 ≤ C ∧
    (fun s : {z : ℂ // k + 1 < z.re} => f s.val) ∈
      closure {p | ∃ (N : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ Finset.range N, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ k) ∧
        p = fun s => ∑ n ∈ Finset.range N, term b s.val n}

theorem main :
    (∀ f : ℂ → ℂ, Expands f ↔ Approximable f) ∧
    (∀ s : ℂ, 1 < s.re →
      LSeriesHasSum 1 s (riemannZeta s) ∧
      LSeriesHasSum (fun n => (μ n : ℂ)) s (riemannZeta s)⁻¹) := by sorry

end OMA.S_mo_238796_c2
