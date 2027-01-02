-- corrects: mo-251013
import Mathlib

/-!
MathOverflow 251013, https://mathoverflow.net/questions/251013

The question does not specify a fractional derivative. We use ordinary derivatives
at positive integers and either one-sided Marchaud derivative at nonintegral orders
(see Ferrari, Weyl and Marchaud Derivatives: A Forgotten History, §7).
We retain both logarithms and the factor s^(n-1) exactly as printed.

On the ray s = 1 + d h, h > 0, d = ±1, the inner logarithm is log h + b
with exp b = d. The outer logarithm may take any determination. Only the germ
is prescribed, so the value at 1 and the continuation away from 1 are arbitrary.
The divergence assertion also applies independently of any choice of derivative.
-/

namespace OMA.S_mo_251013_c2

open Filter MeasureTheory
open scoped Topology

noncomputable def gammaSide (n s : ℝ) : ℂ :=
  (s ^ (n - 1) : ℝ) * Complex.log
    ((Real.pi ^ (-s / 2) : ℝ) * Complex.Gamma (1 + (s : ℂ) / 2))

/-- The literal right-hand function with principal logarithms. Only its
punctured germ will be used, independently of totalized values at 1. -/
noncomputable def principalZetaSide (n s : ℝ) : ℂ :=
  (s ^ (n - 1) : ℝ) * Complex.log (Complex.log ((s : ℂ) - 1) * riemannZeta (s : ℂ))

def ZetaSide (n d : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ b : ℂ, Complex.exp b = (d : ℂ) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ w : ℂ,
      Complex.exp w = ((Real.log h : ℂ) + b) * riemannZeta ((1 + d * h : ℝ) : ℂ) ∧
      f (1 + d * h) = ((1 + d * h) ^ (n - 1) : ℝ) * w

/-- Order k+1, with all lower derivatives actually defined near 1. -/
def Ordinary (k : ℕ) (f : ℝ → ℂ) (z : ℂ) : Prop :=
  (∀ i : ℕ, i < k → ∀ᶠ s in 𝓝 (1 : ℝ), DifferentiableAt ℝ (iteratedDeriv i f) s) ∧
    HasDerivAt (iteratedDeriv k f) z 1

/-- The m-fold difference (1 - shift)^m of a sample sequence, starting at k. -/
def difference (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => u k
  | m + 1, k => difference u m k - difference u m (k + 1)

noncomputable def kernel (n d : ℝ) (m : ℕ) (g : ℝ → ℝ) (h : ℝ) : ℝ :=
  difference (fun k => g (1 + d * ((k : ℝ) * h))) m 0 / h ^ (1 + n)

/-- Improper convergence at both endpoints, allowing conditional convergence. -/
def Improper (g : ℝ → ℝ) (v : ℝ) : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable g volume a b) ∧
    ∃ p q : ℝ, Tendsto (fun a => ∫ h in a..(1 : ℝ), g h) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun b => ∫ h in (1 : ℝ)..b, g h) atTop (𝓝 q) ∧ p + q = v

/-- The common nonzero Marchaud normalization cancels from the proposed equality.
Here z denotes the unnormalized integral, taken componentwise. -/
def MarchaudIntegral (n d : ℝ) (m : ℕ) (f : ℝ → ℂ) (z : ℂ) : Prop :=
  Improper (kernel n d m (fun s => (f s).re)) z.re ∧
  Improper (kernel n d m (fun s => (f s).im)) z.im

theorem main :
    ∀ n : ℝ, 0 < n → ∀ d : ℝ, (d = 1 ∨ d = -1) →
    ZetaSide n d (principalZetaSide n) ∧
    ∀ f : ℝ → ℂ, ZetaSide n d f →
      Tendsto (fun h => (f (1 + d * h)).re) (𝓝[>] 0) atTop ∧
      (∀ k : ℕ, n = (k : ℝ) + 1 →
        ¬ ∃ z : ℂ, Ordinary k (gammaSide n) z ∧ Ordinary k f (-z)) ∧
      (∀ m : ℕ, n < (m : ℝ) →
        ¬ ∃ z : ℂ, MarchaudIntegral n d m (gammaSide n) z ∧ MarchaudIntegral n d m f (-z)) := by
  sorry

end OMA.S_mo_251013_c2
