import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1
import Mathlib

/-! Two separate bounds on values of the continuation at related arguments. -/

open Filter Topology

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (L : ℂ → ℂ) (m : ℤ), MeromorphicAt L 1 →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    Tendsto (fun z : ℂ => ‖L (2*z-1) / L z‖) (𝓝[≠] 1) (𝓝 ((2 : ℝ)^m))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ᶠ z : ℂ in 𝓝[≠] 1, 3 * (2 : ℝ)^(Module.finrank ℤ E.Point) / 4 ≤ ‖L (2*z-1) / L z‖

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∃ᶠ z : ℂ in 𝓝[≠] 1, ‖L (2*z-1) / L z‖ ≤ 3 * (2 : ℝ)^(Module.finrank ℤ E.Point) / 2

lemma isolate (m : ℤ) (r : ℕ)
    (lo : 3 * (2 : ℝ)^r / 4 ≤ 2^m) (hi : (2 : ℝ)^m ≤ 3 * 2^r / 2) :
    m = (r : ℤ) := by
  have hpos : 0 < (2 : ℝ)^r := by positivity
  rcases lt_trichotomy m (r : ℤ) with h | h | h
  · have hm := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Int.lt_iff_add_one_le.mp h)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_one,zpow_natCast] at hm
    linarith
  · exact h
  · have hm := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Int.lt_iff_add_one_le.mp h)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_one,zpow_natCast] at hm
    linarith

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1.H3 := by
  intro ratio lower upper K _ _ _ E _ L hL hr m hm
  have ht := ratio L m (hL.1 1) hm
  exact isolate m _ (ge_of_tendsto_of_frequently ht (lower K E L hL hr))
    (le_of_tendsto_of_frequently ht (upper K E L hL hr))

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R5_H3_R1_H3_R1
