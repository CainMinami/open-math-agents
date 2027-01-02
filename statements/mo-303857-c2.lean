-- corrects: mo-303857
import Mathlib

/-!
Regularity of martingales with respect to spatial parameters, https://mathoverflow.net/questions/303857
Credit: @pankajarm
Partial answer: Kunita's argument (bracket bound, then maximal inequality, then Kolmogorov's chaining), carried out in a
discrete-time model. `M x` is, for each real `x`, a square-integrable martingale in discrete time with `M x 0 = 0`, and
the brackets are sums of products of increments. If, for some `β > 0`, `E(⟨M x⟩ - 2⟨M x, M y⟩ + ⟨M y⟩)` at time `N` is at
most `C |x - y|^(1 + β)` for all `x, y` in `[0,1]`, then, for such `x, y` and every `r > 0`, the probability that
`max_{k ≤ N} |M x k - M y k| ≥ r` is at most `C |x - y|^(1 + β) / r²`; and for every `γ` with `0 < γ < β/2`, almost
surely `x ↦ M x k` is `γ`-Hölder on the dyadic rationals of `[0,1]`, with one (random) constant for all `k ≤ N`.
Continuous time, local martingales, several spatial dimensions, and the higher moments (Burkholder-Davis-Gundy) which
Kunita's theorem uses are not covered.
-/

namespace OMA.S_mo_303857_c2
open MeasureTheory

/-- The bracket of two discrete-time processes at time `N`: the sum of the products of their increments. -/
def bracket {Ω : Type} (X Y : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, (X (k + 1) ω - X k ω) * (Y (k + 1) ω - Y k ω)

/-- The dyadic rationals of `[0,1]`. -/
def dyadics : Set ℝ := {x | ∃ m i : ℕ, i ≤ 2 ^ m ∧ x = i / 2 ^ m}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ ‹MeasurableSpace Ω›) (M : ℝ → ℕ → Ω → ℝ),
    (∀ x, Martingale (M x) F P) → (∀ x k, MemLp (M x k) 2 P) → (∀ x, M x 0 = 0) →
    ∀ (N : ℕ) (C β : ℝ), 0 < β →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, (bracket (M x) (M x) N ω - 2 * bracket (M x) (M y) N ω + bracket (M y) (M y) N ω) ∂P
        ≤ C * |x - y| ^ (1 + β)) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
      P.real {ω | ∃ k ≤ N, r ≤ |M x k ω - M y k ω|} ≤ C * |x - y| ^ (1 + β) / r ^ 2) ∧
    (∀ γ : ℝ, 0 < γ → γ < β / 2 →
      ∀ᵐ ω ∂P, ∃ K : ℝ, ∀ k ≤ N, ∀ x ∈ dyadics, ∀ y ∈ dyadics, |M x k ω - M y k ω| ≤ K * |x - y| ^ γ) := by sorry

end OMA.S_mo_303857_c2
