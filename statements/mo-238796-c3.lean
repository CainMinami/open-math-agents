-- corrects: mo-238796-c2
import Mathlib

/-!
# Ordinary Dirichlet series on a right half-plane

Source: https://mathoverflow.net/questions/238796

We consider ordinary convergence to the given function on some open right
half-plane, with the classical denominators indexed by the positive integers.
Mathlib sets the term at index zero to zero.

The finite approximation criterion is from mo-238796-c2. This edition adds
absolute convergence farther to the right for the same coefficients, recursive
recovery from real arguments, and uniqueness at all positive indices. It gives
additional explicit examples, including an elementary geometric series and the
square of the Riemann zeta function, and an entire function with no expansion.
-/

namespace OMA.S_mo_238796_c3

open Filter Topology LSeries
open scoped ArithmeticFunction.Moebius

def Represents (f : ℂ → ℂ) (σ : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, σ < s.re →
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term a s n) atTop (𝓝 (f s))

def Expands (f : ℂ → ℂ) : Prop :=
  ∃ (σ : ℝ) (a : ℕ → ℂ), Represents f σ a

/-- Arbitrarily good finite fits in the product topology, all with a common
coefficient bound. Each finite set of test points can use a different polynomial. -/
def Approximable (f : ℂ → ℂ) : Prop :=
  ∃ (k C : ℝ), 0 ≤ C ∧
    (fun s : {z : ℂ // k + 1 < z.re} => f s.val) ∈
      closure {p | ∃ (N : ℕ) (b : ℕ → ℂ),
        (∀ n ∈ Finset.range N, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ k) ∧
        p = fun s => ∑ n ∈ Finset.range N, term b s.val n}

def Recovers (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, Tendsto
    (fun x : ℝ => ((n : ℂ) + 1) ^ (x : ℂ) *
      (f (x : ℂ) - ∑ m ∈ Finset.range (n + 1), term a (x : ℂ) m))
    atTop (𝓝 (a (n + 1)))

theorem main :
    (∀ f : ℂ → ℂ, Expands f ↔ Approximable f) ∧
    (∀ (f : ℂ → ℂ) (σ : ℝ) (a : ℕ → ℂ), Represents f σ a →
      (∀ s : ℂ, σ + 1 < s.re → LSeriesHasSum a s (f s)) ∧ Recovers f a) ∧
    (∀ (f : ℂ → ℂ) (σ τ : ℝ) (a b : ℕ → ℂ),
      Represents f σ a → Represents f τ b → ∀ n : ℕ, 0 < n → a n = b n) ∧
    (∀ s : ℂ, 1 < s.re →
      LSeriesHasSum 1 s (riemannZeta s) ∧
      LSeriesHasSum (fun n => (μ n : ℂ)) s (riemannZeta s)⁻¹ ∧
      LSeriesHasSum (fun n => (n.divisors.card : ℂ)) s (riemannZeta s ^ 2)) ∧
    (∀ s : ℂ, 0 < s.re →
      LSeriesHasSum (Set.indicator (Set.range (fun j : ℕ => 2 ^ j)) 1) s
        ((1 - (2 : ℂ) ^ (-s))⁻¹)) ∧
    ¬ Expands (fun s => s) := by
  sorry

end OMA.S_mo_238796_c3
