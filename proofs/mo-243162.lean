import OMAStatements.S_mo_243162
import Mathlib
open Real OMA.S_mo_243162
private lemma legOne (t : ℝ) : leg 1 t t = 0 := by
  unfold leg
  rw [show cosh t * cosh t - sinh t * sinh t * 1 = 1 by nlinarith [sinh_sq t]]
  simp
private lemma argBound (t : ℝ) : 1 ≤ cosh t * cosh t - sinh t * sinh t * (1/2) := by
  nlinarith [sinh_sq t, sq_nonneg (sinh t)]
private lemma legNN (t : ℝ) : 0 ≤ leg (1/2) t t := arcosh_nonneg (argBound t)
private lemma legBound (t : ℝ) (ht : 0 ≤ t) : leg (1/2) t t ≤ 2*t := by
  unfold leg
  rw [← arcosh_cosh (show 0 ≤ 2*t by positivity)]
  apply (arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one (argBound t)) (cosh_pos _)).mpr
  rw [cosh_two_mul]
  nlinarith [sq_nonneg (sinh t)]
private lemma legPos : 0 < leg (1/2) 1 1 := by
  unfold leg
  apply arcosh_pos
  nlinarith [sinh_sq 1, sq_pos_of_pos (sinh_pos_iff.mpr (show (0:ℝ)<1 by norm_num))]
private lemma identityC (x y : ℝ) (hx : 0 < x) : (cosh x * cosh x - cosh (2*y)) / (sinh x * sinh x) = 1-2*(sinh y/sinh x)^2 := by
  have h := sinh_pos_iff.mpr hx
  rw [cosh_two_mul]
  field_simp
  nlinarith [sinh_sq x, sinh_sq y]
private lemma eqCos (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    cmpCos b 1 (1/2) t t = 1 - 2*(sinh (b*leg (1/2) t t/2)/sinh (b*(sqrt 2*t)))^2 := by
  simp only [cmpCos,crossDist,legOne,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (legNN t)]
  convert identityC (b*(sqrt 2*t)) (b*leg (1/2) t t/2) (by positivity) using 1; ring_nf
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243162.main) := by
  rintro ⟨b,hb,h⟩
  let A := sinh (b*leg (1/2) 1 1/2)/sinh (b*(sqrt 2*1))
  have hA : 0 < A := by dsimp only [A]; exact div_pos (sinh_pos_iff.mpr (by have := legPos; positivity)) (sinh_pos_iff.mpr (by positivity))
  have hs : 1 < sqrt 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
  have hd := mul_pos (sub_pos.mpr hs) hb
  obtain ⟨T, ht⟩ := exists_gt (max 1 (1/A / ((sqrt 2-1)*b)))
  obtain ⟨hT, hz⟩ := max_lt_iff.mp ht
  have hp := zero_lt_one.trans hT
  let z := ((sqrt 2-1)*b)*T
  have hz' : 1/A < z := (div_lt_iff₀' hd).mp hz
  have hz0 := ((one_div_pos.mpr hA).trans hz').le
  have hcz := (hz'.trans_le (self_le_sinh_iff.mpr hz0)).trans (sinh_lt_cosh _)
  have hden : sinh (b*T)*cosh z ≤ sinh (b*(sqrt 2*T)) := by
    rw [show b*(sqrt 2*T) = b*T+z by dsimp only [z]; ring, sinh_add]
    linarith [mul_nonneg (cosh_pos (b*T)).le (sinh_nonneg_iff.mpr hz0)]
  have hn := sinh_le_sinh.mpr (show b*leg (1/2) T T/2 ≤ b*T by linarith [mul_le_mul_of_nonneg_left (legBound T hp.le) hb.le])
  have hB : sinh (b*leg (1/2) T T/2)/sinh (b*(sqrt 2*T)) < A := by
    apply (div_lt_iff₀ (sinh_pos_iff.mpr (by positivity))).mpr
    have ha := (div_lt_iff₀ hA).mp hcz
    have hbt := sinh_pos_iff.mpr (mul_pos hb hp)
    nlinarith [mul_le_mul_of_nonneg_left hden hA.le, mul_lt_mul_of_pos_right ha hbt]
  have hnon : 0 ≤ sinh (b*leg (1/2) T T/2)/sinh (b*(sqrt 2*T)) := by
    have hl := legNN T
    apply div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (sinh_nonneg_iff.mpr (by positivity))
  have hc := h 1 (by simp) (1/2) (by constructor <;> norm_num)
    (by rw [cos_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
    1 1 T T one_pos one_pos hT.le hT.le
  rw [eqCos b T hb hp, eqCos b 1 hb one_pos] at hc
  change 1 - 2*_^2 ≤ 1 - 2*A^2 at hc
  linarith [pow_lt_pow_left₀ hB hnon (by decide : 2 ≠ 0)]
