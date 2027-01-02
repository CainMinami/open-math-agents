-- corrects: arxiv-2610.35760
import Mathlib

/-!
The sharp constant in the reciprocal-tail integral bound (Lemma 4.2), https://arxiv.org/abs/2610.35760
Credit: @pankajarm
Background result: the auxiliary Lemma 4.2 of Zhouyu Long's "Endpoint gradient bounds for centered convex maximal operators and probability kernels" bounds
the integral of 1 / σ([a(1 - h), L]) against σ by C/h for 0 < h ≤ 1/2, with C depending only on ℓ and L, for finite measures σ on [ℓ, L].
Here the best constant is computed: for all 0 < ℓ < L and 0 < h < 1, the supremum of this integral over all such σ is exactly
the integer ⌈log(L/ℓ) / (-log(1 - h))⌉. This integer is at most 1 + log(L/ℓ)/h, and for h ≤ 1/2 it is at least log(L/ℓ)/(2h),
so the order 1/h in the lemma cannot be improved.
The gradient bounds of the paper are not covered. The endpoint bound for arbitrary C¹ and nonsmooth convex bodies, which the paper
leaves open, is not addressed.
-/

namespace OMA.S_arxiv_2610_35760_c2

open MeasureTheory

/-- The integral of `1 / σ([a(1 - h), L])` against `σ`, as a lower Lebesgue integral in `[0, ∞]`. -/
noncomputable def tailIntegral (L h : ℝ) (σ : Measure ℝ) : ENNReal :=
  ∫⁻ a, 1 / σ (Set.Icc (a * (1 - h)) L) ∂σ

/-- The values of the integral over all finite measures `σ` on `ℝ` carried by `[ℓ, L]`. -/
def tailValues (ℓ L h : ℝ) : Set ENNReal :=
  {I | ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ (Set.Icc ℓ L)ᶜ = 0 ∧ I = tailIntegral L h σ}

/-- The integer `⌈log(L/ℓ) / (-log(1 - h))⌉`. -/
noncomputable def sharpConst (ℓ L h : ℝ) : ℕ :=
  ⌈Real.log (L / ℓ) / -Real.log (1 - h)⌉₊

theorem main : ∀ (ℓ L h : ℝ), 0 < ℓ → ℓ < L → 0 < h → h < 1 →
    IsLUB (tailValues ℓ L h) (sharpConst ℓ L h : ENNReal) ∧
    (sharpConst ℓ L h : ℝ) ≤ 1 + Real.log (L / ℓ) / h ∧
    (h ≤ 1 / 2 → Real.log (L / ℓ) / (2 * h) ≤ (sharpConst ℓ L h : ℝ)) := by sorry

end OMA.S_arxiv_2610_35760_c2
