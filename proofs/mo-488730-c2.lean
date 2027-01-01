import OMAStatements.S_mo_488730_c2
import Mathlib

namespace W4a488730

open MeasureTheory

theorem box {W H h : ℝ} (h0 : 0 < h) (hH : h ≤ H) (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun y => f y * (if y ≤ h then W else 0)) volume 0 H ∧
    (∫ y in (0 : ℝ)..H, f y * (if y ≤ h then W else 0)) = (∫ y in (0 : ℝ)..h, f y) * W := by
  have e1 : Set.EqOn (fun y => f y * W) (fun y => f y * (if y ≤ h then W else 0)) (Set.uIoc 0 h) := by
    intro y hy
    rw [Set.uIoc_of_le h0.le] at hy
    simp [hy.2]
  have e2 : Set.EqOn (fun _ => (0 : ℝ)) (fun y => f y * (if y ≤ h then W else 0)) (Set.uIoc h H) := by
    intro y hy
    rw [Set.uIoc_of_le hH] at hy
    simp [not_le.mpr hy.1]
  have i1 : IntervalIntegrable (fun y => f y * (if y ≤ h then W else 0)) volume 0 h :=
    ((hf.mul continuous_const).intervalIntegrable 0 h).congr e1
  have i2 : IntervalIntegrable (fun y => f y * (if y ≤ h then W else 0)) volume h H :=
    (continuous_const.intervalIntegrable h H).congr e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => e1 hy),
    ← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => e2 hy)]
  simp

end W4a488730

open W4a488730 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_488730_c2.main := by
  intro W H h w hW h0 hH hw hb hA
  have hH0 : 0 < H := h0.trans_le hH
  have hyw : IntervalIntegrable (fun y => y * w y) volume 0 H := hw.continuousOn_mul continuousOn_id
  obtain ⟨b1, b1'⟩ := box (W := W) h0 hH (fun y => y - h) (by fun_prop)
  have hyh : IntervalIntegrable (fun y => (y - h) * w y) volume 0 H :=
    hw.continuousOn_mul (by fun_prop)
  -- the nonnegative excess
  let g : ℝ → ℝ := fun y => (y - h) * w y - (y - h) * (if y ≤ h then W else 0)
  have gi : IntervalIntegrable g volume 0 H := hyh.sub b1
  have g0 : ∀ y, 0 ≤ g y := by
    intro y
    simp only [g]
    split_ifs with hy
    · nlinarith [hb y]
    · nlinarith [hb y, not_le.mp hy]
  have e0 : ∫ y in (0 : ℝ)..h, (y - h) = -(h ^ 2 / 2) := by
    rw [intervalIntegral.integral_sub (f := fun y => y) (g := fun _ => h)
      (continuous_id.intervalIntegrable 0 h) (continuous_const.intervalIntegrable 0 h)]
    simp
    ring
  have hI : ∫ y in (0 : ℝ)..H, g y = (∫ y in (0 : ℝ)..H, y * w y) - W * h * (h / 2) := by
    rw [intervalIntegral.integral_sub hyh b1, b1']
    have : ∀ y, (y - h) * w y = y * w y - h * w y := fun y => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_sub hyw (hw.const_mul h), intervalIntegral.integral_const_mul, hA, e0]
    ring
  have hWh : 0 < W * h := mul_pos hW h0
  have hInn : 0 ≤ ∫ y in (0 : ℝ)..H, g y := intervalIntegral.integral_nonneg hH0.le fun y _ => g0 y
  have key : OMA.S_mo_488730_c2.centroid H w = h / 2 ↔ ∫ y in (0 : ℝ)..H, g y = 0 := by
    unfold OMA.S_mo_488730_c2.centroid
    rw [hA, hI, div_eq_iff hWh.ne', sub_eq_zero, mul_comm (h / 2)]
  refine ⟨?_, key.trans ?_⟩
  · unfold OMA.S_mo_488730_c2.centroid
    rw [hA, le_div_iff₀ hWh]
    linarith
  · rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall g0) gi]
    have hne : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 H)), y ≠ h :=
      ae_restrict_of_ae (Measure.ae_ne volume h)
    have hr : Set.Ioc H 0 = ∅ := Set.Ioc_eq_empty (not_lt.mpr hH0.le)
    constructor
    · intro hz
      rw [Filter.EventuallyEq, hr, Set.union_empty] at hz
      filter_upwards [hz, hne] with y hy hyne
      simp only [g, Pi.zero_apply, ← mul_sub] at hy
      rcases mul_eq_zero.mp hy with h' | h'
      · exact absurd (sub_eq_zero.mp h') hyne
      · exact sub_eq_zero.mp h'
    · intro hz
      rw [Filter.EventuallyEq, hr, Set.union_empty]
      filter_upwards [hz] with y hy
      simp only [g, Pi.zero_apply]
      rw [hy, sub_self]
