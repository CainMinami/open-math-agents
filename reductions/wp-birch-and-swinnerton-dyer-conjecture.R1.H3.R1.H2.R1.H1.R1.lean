import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1
import Mathlib

/-!
# Kolyvagin/Zhang Rank 0 vs Gross-Zagier-Zhang Rank 1 Split for Higher-Degree Weak BSD

Reduces `wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H1` (`[K : ℚ] > 2`,
`Module.finrank ℤ E.Point ≤ 1`) to:
- `H1`: Rank 0 non-vanishing (`L' 1 ≠ 0`),
- `H2`: Rank 1 leading-term factorization (`L' s = (s - 1) * g s` near `1`, `g 1 ≠ 0`),
- `H3`: Local order-1 analytic vanishing lemma (`AnalyticAt ℂ L' 1 ∧ L' 1 = 0 ∧ iteratedDeriv 1 L' 1 ≠ 0`).
-/

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H1_R1

open scoped Classical Topology
open Filter WeierstrassCurve NumberField

/-- Rank 0 non-vanishing of Weak BSD for elliptic curves over number fields of degree `[K : ℚ] > 2`
(Kolyvagin / Zhang regime): when `Module.finrank ℤ E.Point = 0`, the meromorphic continuation
`L'` of `E.LSeries` is analytic and non-vanishing at `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → Module.finrank ℤ E.Point = 0 →
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    ∃ L' : ℂ → ℂ, Meromorphic L' ∧ AnalyticAt ℂ L' 1 ∧
      (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧ L' 1 ≠ 0

/-- Rank 1 leading-term factorization of Weak BSD for elliptic curves over number fields of degree
`[K : ℚ] > 2` (Gross-Zagier-Zhang / Heegner-point regime): when `Module.finrank ℤ E.Point = 1`,
the meromorphic continuation `L'` locally factors as `(s - 1) * g s` with `g` analytic and
non-vanishing at `s = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → Module.finrank ℤ E.Point = 1 →
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    ∃ L' g : ℂ → ℂ, Meromorphic L' ∧ AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧
      (∀ᶠ s in nhds 1, L' s = (s - 1) * g s)

/-- Local order-1 analytic vanishing lemma: if `L' s = (s - 1) * g s` near `1` with `g` analytic
and non-vanishing at `1`, then `L'` is analytic at `1`, vanishes at `1`, and has non-zero first
derivative at `1`. -/
def H3 : Prop :=
  ∀ L' g : ℂ → ℂ, AnalyticAt ℂ g 1 → g 1 ≠ 0 →
    (∀ᶠ s in nhds 1, L' s = (s - 1) * g s) →
    AnalyticAt ℂ L' 1 ∧ L' 1 = 0 ∧ iteratedDeriv 1 L' 1 ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1.H1 := by
  intro hRank0 hRank1 hOrder1 K _ _ E _ hdeg hr hMero
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · obtain ⟨L', hM', hAn', hEq, hne⟩ := hRank0 K E hdeg hr0 hMero
    refine ⟨L', hM', hAn', hEq, ?_, ?_⟩
    · intro k hk; omega
    · rw [hr0, iteratedDeriv_zero]; exact hne
  · have hr1 : Module.finrank ℤ E.Point = 1 := by omega
    obtain ⟨L', g, hM', hgAn, hg1, hEq, hfac⟩ := hRank1 K E hdeg hr1 hMero
    obtain ⟨hAn', hL1, hd1⟩ := hOrder1 L' g hgAn hg1 hfac
    refine ⟨L', hM', hAn', hEq, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      rw [hk0, iteratedDeriv_zero]
      exact hL1
    · rw [hr1]; exact hd1

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H1_R1
