import OMAStatements.S_mo_501971_c2
import Mathlib

namespace KN501971

open Filter Topology OMA.S_mo_501971_c2

lemma knNorm_pos {N : ℕ} (r a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hpos : ∃ j, 0 < a j) (t : ℝ) :
    0 < knNorm r a t := by
  obtain ⟨j, hj⟩ := hpos
  unfold knNorm
  refine Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (Real.exp_pos _).le) ⟨j, Finset.mem_univ _, ?_⟩
  exact mul_pos hj (Real.exp_pos _)

/-- Limit of one rescaled term as `t → -∞`. -/
lemma term_lim {N : ℕ} (r a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (r₀ : ℝ) (hmin : ∀ j, 0 < a j → r₀ ≤ r j) (j : Fin N) :
    Tendsto (fun t => a j * Real.exp (2 * (r j - r₀) * t)) atBot
      (𝓝 (if r j = r₀ then a j else 0)) := by
  by_cases hj : r j = r₀
  · rw [if_pos hj]
    simp [hj]
  · rw [if_neg hj]
    by_cases haj : a j = 0
    · simp [haj]
    · by_cases hapos : 0 < a j
      · have hlt : 0 < 2 * (r j - r₀) := by
          have := hmin j hapos
          have : r₀ < r j := lt_of_le_of_ne this (Ne.symm hj)
          linarith
        have h1 : Tendsto (fun t : ℝ => 2 * (r j - r₀) * t) atBot atBot :=
          Tendsto.const_mul_atBot hlt tendsto_id
        have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (a j)
        simpa using h2
      · exact absurd (lt_of_le_of_ne (ha j) (Ne.symm haj)) hapos

/-- Lower limit of the weight. -/
lemma lower {N : ℕ} (r a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (r₀ : ℝ)
    (hmin : ∀ j, 0 < a j → r₀ ≤ r j) (hex : ∃ j, 0 < a j ∧ r j = r₀) :
    Tendsto (knWeight r a) atBot (𝓝 r₀) := by
  set L : Fin N → ℝ := fun j => if r j = r₀ then a j else 0 with hL
  have hD : Tendsto (fun t => ∑ j, a j * Real.exp (2 * (r j - r₀) * t)) atBot (𝓝 (∑ j, L j)) :=
    tendsto_finsetSum _ fun j _ => term_lim r a ha r₀ hmin j
  have hNum : Tendsto (fun t => ∑ j, r j * (a j * Real.exp (2 * (r j - r₀) * t))) atBot
      (𝓝 (∑ j, r j * L j)) :=
    tendsto_finsetSum _ fun j _ => (term_lim r a ha r₀ hmin j).const_mul (r j)
  have hNumEq : ∑ j, r j * L j = r₀ * ∑ j, L j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hL]
    split_ifs with h
    · rw [h]
    · simp
  have hD0 : 0 < ∑ j, L j := by
    obtain ⟨j, hj, hjr⟩ := hex
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · simp only [hL]; split_ifs
      · exact ha i
      · exact le_rfl
    · simp only [hL, if_pos hjr]; exact hj
  have hlim := hNum.div hD hD0.ne'
  rw [hNumEq, mul_div_assoc, div_self hD0.ne', mul_one] at hlim
  refine hlim.congr fun t => ?_
  -- rescale numerator and denominator by `e^{2 r₀ t}`
  unfold knWeight knNorm
  have hE : ∀ j, Real.exp (2 * r j * t) = Real.exp (2 * r₀ * t) * Real.exp (2 * (r j - r₀) * t) := by
    intro j
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [hE]
  have he : Real.exp (2 * r₀ * t) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : ∑ j, r j * (a j * (Real.exp (2 * r₀ * t) * Real.exp (2 * (r j - r₀) * t))) =
      Real.exp (2 * r₀ * t) * ∑ j, r j * (a j * Real.exp (2 * (r j - r₀) * t)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have h2 : ∑ j, a j * (Real.exp (2 * r₀ * t) * Real.exp (2 * (r j - r₀) * t)) =
      Real.exp (2 * r₀ * t) * ∑ j, a j * Real.exp (2 * (r j - r₀) * t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [h1, h2, mul_div_mul_left _ _ he]
  rfl

lemma weight_neg {N : ℕ} (r a : Fin N → ℝ) (t : ℝ) :
    knWeight r a t = -knWeight (fun j => -r j) a (-t) := by
  unfold knWeight knNorm
  have : ∀ j, 2 * -r j * -t = 2 * r j * t := fun j => by ring
  simp only [this, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end KN501971

open Filter Topology OMA.S_mo_501971_c2 KN501971 in
theorem OMA.solution : type_of% @OMA.S_mo_501971_c2.main := by
  intro N r a ha hpos
  refine ⟨fun t => ?_, fun r₀ hmin hex => lower r a ha r₀ hmin hex, fun r₁ hmax hex => ?_⟩
  · have hS : HasDerivAt (knNorm r a) (∑ j, a j * (Real.exp (2 * r j * t) * (2 * r j))) t := by
      have : knNorm r a = fun s => ∑ j ∈ Finset.univ, a j * Real.exp (2 * r j * s) := by
        funext s; rfl
      rw [this]
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h := ((hasDerivAt_id t).const_mul (2 * r j)).exp.const_mul (a j)
      simpa using h
    have hL := hS.log (knNorm_pos r a ha hpos t).ne'
    convert hL using 1
    unfold knWeight
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have hlow := lower (fun j => -r j) a ha (-r₁) (fun j hj => by simp [hmax j hj])
      (by obtain ⟨j, hj, hjr⟩ := hex; exact ⟨j, hj, by simp [hjr]⟩)
    have h2 : Tendsto (fun t => -knWeight (fun j => -r j) a (-t)) atTop (𝓝 (-(-r₁))) :=
      (hlow.comp tendsto_neg_atTop_atBot).neg
    rw [neg_neg] at h2
    refine h2.congr fun t => ?_
    rw [weight_neg r a t]
