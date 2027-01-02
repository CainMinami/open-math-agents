import OMAStatements.S_mo_277570_c2
import Mathlib

open OMA.S_mo_277570_c2

/-- A cubic in one variable vanishing at `±α, ±β` with `0 < α < β` is zero. -/
private lemma cubic_four_roots {e0 e1 e2 e3 α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (h1 : e0 + e1 * α + e2 * α ^ 2 + e3 * α ^ 3 = 0)
    (h2 : e0 - e1 * α + e2 * α ^ 2 - e3 * α ^ 3 = 0)
    (h3 : e0 + e1 * β + e2 * β ^ 2 + e3 * β ^ 3 = 0)
    (h4 : e0 - e1 * β + e2 * β ^ 2 - e3 * β ^ 3 = 0) :
    e0 = 0 ∧ e1 = 0 ∧ e2 = 0 ∧ e3 = 0 := by
  have hβ : 0 < β := hα.trans hαβ
  have hd : α ^ 2 - β ^ 2 ≠ 0 := by nlinarith
  have o1 : e1 + e3 * α ^ 2 = 0 := by
    have : α * (e1 + e3 * α ^ 2) = 0 := by linear_combination (h1 - h2) / 2
    exact (mul_eq_zero.mp this).resolve_left hα.ne'
  have o2 : e1 + e3 * β ^ 2 = 0 := by
    have : β * (e1 + e3 * β ^ 2) = 0 := by linear_combination (h3 - h4) / 2
    exact (mul_eq_zero.mp this).resolve_left hβ.ne'
  have e3z : e3 = 0 := by
    have : e3 * (α ^ 2 - β ^ 2) = 0 := by linear_combination o1 - o2
    exact (mul_eq_zero.mp this).resolve_right hd
  have e2z : e2 = 0 := by
    have : e2 * (α ^ 2 - β ^ 2) = 0 := by linear_combination (h1 + h2 - h3 - h4) / 2
    exact (mul_eq_zero.mp this).resolve_right hd
  refine ⟨?_, ?_, e2z, e3z⟩
  · linear_combination (h1 + h2) / 2 - α ^ 2 * e2z
  · linear_combination o1 - α ^ 2 * e3z

private lemma cubic_axis (c : Fin 10 → ℝ) (t : ℝ) :
    cubic c t 0 = c 0 + c 1 * t + c 3 * t ^ 2 + c 6 * t ^ 3 := by
  unfold cubic; ring

theorem OMA.solution : type_of% @OMA.S_mo_277570_c2.main := by
  intro c d a b ha hab hra hrb hor
  set α := Real.sqrt a
  set β := Real.sqrt b
  have hα : 0 < α := Real.sqrt_pos.mpr ha
  have hαβ : α < β := Real.sqrt_lt_sqrt ha.le hab
  have hα2 : α ^ 2 = a := Real.sq_sqrt ha.le
  have hβ2 : β ^ 2 = b := Real.sq_sqrt (ha.trans hab).le
  -- `P` vanishes on the positive `x`-axis: `t P(t,0)` vanishes at `±α, ±β`
  have root (s : ℝ) (hs : s ≠ 0) (h : s ^ 2 + 0 ^ 2 = a ∨ s ^ 2 + 0 ^ 2 = b) : cubic c s 0 = 0 := by
    have hr : radial c d s 0 = 0 := h.elim (hra s 0) (hrb s 0)
    unfold radial at hr
    simpa [hs] using hr
  have hP : ∀ t, cubic c t 0 = 0 := by
    have r1 := root α hα.ne' (Or.inl (by rw [hα2]; ring))
    have r2 := root (-α) (neg_ne_zero.mpr hα.ne') (Or.inl (by rw [neg_sq, hα2]; ring))
    have r3 := root β (hα.trans hαβ).ne' (Or.inr (by rw [hβ2]; ring))
    have r4 := root (-β) (neg_ne_zero.mpr (hα.trans hαβ).ne') (Or.inr (by rw [neg_sq, hβ2]; ring))
    rw [cubic_axis] at r1 r2 r3 r4
    obtain ⟨z0, z1, z2, z3⟩ := cubic_four_roots hα hαβ r1 (by linear_combination r2) r3
      (by linear_combination r4)
    intro t
    rw [cubic_axis, z0, z1, z2, z3]
    ring
  -- the angular part along the axis changes sign between `α` and `β`
  let f : ℝ → ℝ := fun t => angular c d t 0
  have fc : ContinuousOn f (Set.Icc α β) := by
    apply Continuous.continuousOn
    simp only [f, angular, cubic]
    fun_prop
  have fa : f α = angular c d α 0 := rfl
  have fb : f β = angular c d β 0 := rfl
  have onA : α ^ 2 + 0 ^ 2 = a := by rw [hα2]; ring
  have onB : β ^ 2 + 0 ^ 2 = b := by rw [hβ2]; ring
  obtain ⟨t, ⟨ht1, ht2⟩, hft⟩ : ∃ t ∈ Set.Ioo α β, f t = 0 := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hαβ.le fc ⟨by rw [fb]; exact h2 _ _ onB, by rw [fa]; exact h1 _ _ onA⟩
    · exact intermediate_value_Ioo hαβ.le fc ⟨by rw [fa]; exact h1 _ _ onA, by rw [fb]; exact h2 _ _ onB⟩
  have htpos : 0 < t := hα.trans ht1
  have hQ : cubic d t 0 = 0 := by
    have : t * cubic d t 0 = 0 := by simpa [f, angular] using hft
    exact (mul_eq_zero.mp this).resolve_left htpos.ne'
  refine ⟨t, 0, ?_, ?_, hP t, hQ⟩
  · nlinarith
  · nlinarith
