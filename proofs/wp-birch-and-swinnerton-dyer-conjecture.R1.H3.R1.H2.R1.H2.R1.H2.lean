import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1.H2.R1

/-!
# General Order-`r` Analytic Vanishing & Leading Derivative Theorem (`H2`)

Proves `OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1.H2`:
if `g : ℂ → ℂ` is analytic and non-vanishing at `1` and `L'(s) = (s - 1) ^ r * g(s)` in a
neighborhood of `1`, then `L'` is analytic at `1`, `iteratedDeriv k L' 1 = 0` for all `k < r`,
and `iteratedDeriv r L' 1 ≠ 0`.
-/

namespace BSDR2H2Proof

open scoped Classical Topology
open Filter

private lemma analyticOrderAt_sub_one :
    analyticOrderAt (fun s : ℂ => s - 1) (1 : ℂ) = ((1 : ℕ) : ℕ∞) := by
  have hAn : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := analyticAt_id.sub analyticAt_const
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAn]
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · simp [iteratedDeriv_one]

private lemma analyticOrderAt_sub_one_pow (r : ℕ) :
    analyticOrderAt (fun s : ℂ => (s - 1) ^ r) (1 : ℂ) = (r : ℕ) := by
  induction r with
  | zero =>
    have hAn : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 1 := analyticAt_const
    simpa using hAn.analyticOrderAt_eq_zero.mpr one_ne_zero
  | succ r ih =>
    have h1 : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) 1 :=
      (analyticAt_id.sub analyticAt_const).pow r
    have h2 : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 :=
      analyticAt_id.sub analyticAt_const
    have hmul : (fun s : ℂ => (s - 1) ^ (r + 1)) =
        (fun s : ℂ => (s - 1) ^ r) * (fun s : ℂ => s - 1) := by
      funext s; exact pow_succ (s - 1) r
    rw [hmul, analyticOrderAt_mul h1 h2, ih, analyticOrderAt_sub_one]
    norm_cast

theorem h2_main : OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro r L' g hAg hg1 hFac
  have hEq : L' =ᶠ[𝓝 (1 : ℂ)] fun s => (s - 1) ^ r * g s := hFac
  have hApow : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r) 1 :=
    (analyticAt_id.sub analyticAt_const).pow r
  have hAprod : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ r * g s) 1 := hApow.mul hAg
  have hAL' : AnalyticAt ℂ L' 1 := hAprod.congr hEq.symm
  have hord : analyticOrderAt L' 1 = (r : ℕ) := by
    rw [analyticOrderAt_congr hEq]
    change analyticOrderAt ((fun s : ℂ => (s - 1) ^ r) * g) 1 = (r : ℕ)
    rw [analyticOrderAt_mul hApow hAg, analyticOrderAt_sub_one_pow r,
        hAg.analyticOrderAt_eq_zero.mpr hg1, add_zero]
  exact ⟨hAL', (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAL').mp hord⟩

end BSDR2H2Proof

theorem OMA.solution : OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1_H2_R1.H2 :=
  BSDR2H2Proof.h2_main
