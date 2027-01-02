import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1
import Mathlib

-- Reduction wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H2.R1 of step wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H2

/-!
# Order-`r` Leading-Term Factorization Reduction for Higher-Rank Weak BSD (`[K : Q] > 2`, `r >= 2`)

Reduces `OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1.H2` (analytic-at-1
derivative form of Weak BSD for Mordell-Weil rank `r >= 2` over number fields of degree `[K : Q] > 2`)
to:
* `H1`: local leading-term factorization `L'(s) = (s - 1) ^ r * g(s)` near `s = 1` with `g` analytic
  and non-vanishing at `1`;
* `H2`: general order-`r` analytic vanishing and non-vanishing `r`-th derivative theorem for any
  local factorization `L'(s) = (s - 1) ^ r * g(s)`.
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1

open scoped Classical Topology
open Filter Set OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open WeierstrassCurve NumberField IsDedekindDomain

/-- Local leading-term factorization form of Weak BSD for Mordell-Weil rank `>= 2` over number
fields of degree `> 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℤ E.Point →
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    ∃ L' g : ℂ → ℂ, Meromorphic L' ∧ AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧
      (∀ᶠ s in nhds (1 : ℂ), L' s = (s - 1) ^ (Module.finrank ℤ E.Point) * g s)

/-- General order-`r` analytic vanishing and leading derivative theorem for local factorizations
`L'(s) = (s - 1) ^ r * g(s)` near `s = 1`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (L' g : ℂ → ℂ),
    AnalyticAt ℂ g 1 → g 1 ≠ 0 →
    (∀ᶠ s in nhds (1 : ℂ), L' s = (s - 1) ^ r * g s) →
    AnalyticAt ℂ L' 1 ∧
      (∀ k < r, iteratedDeriv k L' 1 = 0) ∧
      iteratedDeriv r L' 1 ≠ 0

theorem main : H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ E _ hdeg hrank hmero
  obtain ⟨L', g, hM', hAg, hg1, hEq, hFac⟩ := h1 K E hdeg hrank hmero
  obtain ⟨hAL', hvan, hne⟩ := h2 (Module.finrank ℤ E.Point) L' g hAg hg1 hFac
  exact ⟨L', hM', hAL', hEq, hvan, hne⟩

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1
