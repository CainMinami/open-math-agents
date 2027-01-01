import OMAStatements.S_mo_284164_c2
import Mathlib

open Set

namespace X3_284164

theorem noOne : ¬ ∃ Φ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
    ∀ x y : ℝ, x * y = Φ (a x + b y) := by
  rintro ⟨Φ, a, b, ha, hb, h⟩
  have hb01 : b 0 ≠ b 1 := by
    intro e
    have h1 := h 1 0
    have h2 := h 1 1
    rw [e] at h1
    rw [← h1] at h2
    norm_num at h2
  have hsub : Ioo (min (b 0) (b 1)) (max (b 0) (b 1)) ⊆ b '' uIcc 0 1 := by
    intro v hv
    apply intermediate_value_uIcc hb.continuousOn
    rw [mem_uIcc]
    rcases le_total (b 0) (b 1) with hl | hl
    · left
      rw [min_eq_left hl, max_eq_right hl] at hv
      exact ⟨hv.1.le, hv.2.le⟩
    · right
      rw [min_eq_right hl, max_eq_left hl] at hv
      exact ⟨hv.1.le, hv.2.le⟩
  have hm : (b 0 + b 1) / 2 ∈ Ioo (min (b 0) (b 1)) (max (b 0) (b 1)) := by
    rcases lt_or_gt_of_ne hb01 with hl | hl
    · rw [min_eq_left hl.le, max_eq_right hl.le]
      constructor <;> linarith
    · rw [min_eq_right hl.le, max_eq_left hl.le]
      constructor <;> linarith
  obtain ⟨y0, -, hy0⟩ := hsub hm
  have hy0ne : y0 ≠ 0 := by
    rintro rfl
    apply hb01
    linarith
  set g : ℝ → ℝ := fun x => a x + b y0 - a 0 with hg
  have gc : Continuous g := by
    rw [hg]
    fun_prop
  have hopen : IsOpen (g ⁻¹' Ioo (min (b 0) (b 1)) (max (b 0) (b 1))) := isOpen_Ioo.preimage gc
  have h0 : (0 : ℝ) ∈ g ⁻¹' Ioo (min (b 0) (b 1)) (max (b 0) (b 1)) := by
    have : g 0 = (b 0 + b 1) / 2 := by rw [hg]; simp [hy0]
    rw [mem_preimage, this]
    exact hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  have hx : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨y1, -, hy1⟩ := hsub (hball hx)
  have e1 := h (ε / 2) y0
  have e2 := h 0 y1
  have : a 0 + b y1 = a (ε / 2) + b y0 := by
    rw [hy1, hg]
    ring
  rw [this, ← e1, zero_mul] at e2
  rcases mul_eq_zero.mp e2.symm with h' | h'
  · linarith
  · exact hy0ne h'

end X3_284164

theorem OMA.solution : type_of% @OMA.S_mo_284164_c2.main := by
  refine ⟨⟨fun t => t ^ 2 / 4, fun t => -(t ^ 2 / 4), by fun_prop, by fun_prop, ?_⟩, X3_284164.noOne⟩
  intro x y
  ring
