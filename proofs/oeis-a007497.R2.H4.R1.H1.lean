import OMAReductions.R_oeis_a007497_R2_H4_R1
import Mathlib

namespace Window7497
open Real

lemma lower (u : ℝ) (hu : -1.2 ≤ u) :
    0.335 * (0.715 - 0.590*u) ≤ 1000 * (exp (8+u))⁻¹ * (0.715 + u/8) := by
  have hA : 0 ≤ 0.715 + u/8 := by linarith
  have h8 : 0.335 ≤ 1000 * (exp 8)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    have he : exp 8 ≤ 2.7183 ^ (8:ℕ) := by
      rw [show (8:ℝ) = (8:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.trans (by norm_num)).le _
    linarith
  have he : 0.715 - 0.590*u ≤ exp (-u) * (0.715 + u/8) := by
    by_cases h : u ≤ 2
    · have h0 : 0 ≤ -u/2+1 := by linarith
      have h1 := pow_le_pow_left₀ h0 (add_one_le_exp (-u/2)) 2
      rw [sq, sq, ← exp_add,show -u/2 + -u/2 = -u by ring] at h1
      apply le_trans _ (mul_le_mul_of_nonneg_right h1 hA)
      nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 0.715/4-1/8+u/32 by linarith)]
    · exact le_trans (by linarith : 0.715 - 0.590*u ≤ 0) (mul_nonneg (exp_pos _).le hA)
  rw [exp_add,mul_inv,← exp_neg u]
  calc
    _ ≤ 0.335 * (exp (-u) * (0.715 + u/8)) := by gcongr
    _ ≤ (1000 * (exp 8)⁻¹) * (exp (-u) * (0.715 + u/8)) :=
      mul_le_mul_of_nonneg_right h8 (mul_nonneg (exp_pos _).le hA)
    _ = _ := by ring

lemma log_line (w : ℝ) (hw : 0 < w) :
    2.534 * (log w - 0.931) ≤ w-2.534 := by
  have h : log 2.534 < 0.931 := by
    apply (log_lt_iff_lt_exp (by norm_num)).mpr
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.931) 7)
    norm_num [Finset.sum_range_succ]
  have t := log_le_sub_one_of_pos (by positivity : 0 < w/2.534)
  rw [log_div hw.ne' (by norm_num),le_sub_iff_add_le,le_div_iff₀ (by norm_num : (0:ℝ)<2.534)] at t
  linarith

lemma bridge {x : ℝ} (hx : 1000 ≤ x) (ht : x < 32768) :
    let v := log (2058 + (x - 1000) * log (2 * log x))
    891 / 500 * v + 649 / 1000 / v < 2 * log x := by
  let s := log x
  let u := s - 8
  have xp : 0 < x := by linarith
  have s1 : 6.8 ≤ s := by
    have h := log_le_log (by positivity : (0:ℝ) < 2^2 * 3^5)
      (show (2:ℝ)^2 * 3^5 ≤ x by linarith)
    rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
    norm_num at h
    unfold s
    linarith only [h,log_two_gt_d9,log_three_gt_d9]
  have s2 : s ≤ 10.5 := by
    have h := log_le_log xp (show x ≤ (2:ℝ)^15 by linarith)
    rw [log_pow] at h
    norm_num at h
    unfold s
    linarith only [h,log_two_lt_d9]
  have lpos : 0 < log (2*s) := log_pos (by linarith)
  have ltop : log (2*s) ≤ 2.773 + u/8 := by
    have h := log_le_sub_one_of_pos (by linarith : 0 < (2*s)/2^4)
    rw [log_div (by linarith) (by norm_num), log_pow] at h
    norm_num at h
    unfold u
    linarith only [h,log_two_lt_d9]
  let E := 2058+(x-1000)*log (2*s)
  have hE : (2:ℝ)^11 ≤ E := by
    unfold E
    linarith [mul_nonneg (sub_nonneg.mpr hx) lpos.le]
  have ep : 0 < E := lt_of_lt_of_le (by norm_num) hE
  have vg : 7.5 ≤ log E := by
    have h := log_le_log (by positivity) hE
    rw [log_pow] at h
    norm_num at h
    linarith only [h,log_two_gt_d9]
  have ub : E / x ≤ 2.773 + u/8 - 0.335 * (0.715-0.590*u) := by
    have t := lower u (by unfold u; linarith)
    rw [show 8+u = log x by unfold u s; ring, exp_log xp] at t
    have h : E / x ≤ (2058+(x-1000)*(2.773 + u/8))/x :=
      div_le_div_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left ltop (by linarith : 0 ≤ x-1000)) _) xp.le
    apply h.trans
    rw [show (2058+(x-1000)*(2.773 + u/8))/x =
      2.773 + u/8 - 1000*x⁻¹*(0.715+u/8) by field_simp; ring]
    linarith only [t]
  have hlog := log_line _ (div_pos ep xp)
  rw [log_div ep.ne' xp.ne'] at hlog
  change 2.534 * (log E - s - 0.931) ≤ _ at hlog
  unfold u at ub
  have vl : log E ≤ 12 := by linarith only [hlog,ub,s2]
  have hrec : 1 / log E ≤ (19.5-log E) / 90 := by
    rw [div_le_iff₀ (by linarith : 0 < log E)]
    nlinarith [mul_nonneg (sub_nonneg.mpr vg) (sub_nonneg.mpr vl)]
  change 891 / 500 * log E + 649 / 1000 / log E < 2 * s
  rw [div_eq_mul_one_div (649 / 1000)]
  linarith only [hrec,hlog,ub,s2,s1]

lemma size : log (↑(598929866158841291234429102104773596680022901886040339958748879253134990957007723506471033753814082576958239997859060030896842518655880693031539562722775300979257221557825105922641872210882946923790110591331254061247076345193539475988707705240864448082648234094127179054047316106186784320381272413114714178908812369896902243533301138332868827219222093945299779442418530267715731092930529590862849393153324305244288060501388656775132064189339941865124764841471198012377077960600065491885824219044197136684031232119542854868419463059534766673917642289895012578990174300793333055743424327631350387094890786518453567991416730679256150657751154027827390349087203092330292590170504761145062517779581859277622650134555228912966088480621676719547375234432656935889788543319872457612708277023766801027751649833361887353338270602876119669171664381050470632574156800000000000000000000000000000000000000000 : ℕ) : ℝ) ≤ 2058 := by
  let z : ℕ := 598929866158841291234429102104773596680022901886040339958748879253134990957007723506471033753814082576958239997859060030896842518655880693031539562722775300979257221557825105922641872210882946923790110591331254061247076345193539475988707705240864448082648234094127179054047316106186784320381272413114714178908812369896902243533301138332868827219222093945299779442418530267715731092930529590862849393153324305244288060501388656775132064189339941865124764841471198012377077960600065491885824219044197136684031232119542854868419463059534766673917642289895012578990174300793333055743424327631350387094890786518453567991416730679256150657751154027827390349087203092330292590170504761145062517779581859277622650134555228912966088480621676719547375234432656935889788543319872457612708277023766801027751649833361887353338270602876119669171664381050470632574156800000000000000000000000000000000000000000
  change log (z:ℝ) ≤ 2058
  have hz : 0 < (z:ℝ) := by exact_mod_cast (by unfold z; decide +kernel : 0 < z)
  have a : z * 10000 ≤ 10455 * 2^2969 := by unfold z; decide +kernel
  have b : (z:ℝ) * 10000 ≤ 10455 * 2^2969 := by exact_mod_cast a
  have hi : (z:ℝ) / 2^2969 ≤ 10455 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact b
  have h := log_le_sub_one_of_pos (by positivity : 0 < (z:ℝ) / 2^2969)
  rw [log_div hz.ne' (by positivity), log_pow] at h
  have he : log (z:ℝ) - 2969 * log 2 ≤ 10455/10000 - 1 := by
    rw [show (2969:ℝ) = ↑(2969:ℕ) by norm_num]
    exact h.trans (sub_le_sub hi le_rfl)
  apply (sub_le_iff_le_add.mp he).trans
  calc
    _ ≤ 10455/10000 - 1 + 2969 * 0.6931471808 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left log_two_lt_d9.le (by norm_num))
    _ ≤ (2058:ℝ) := by norm_num

end Window7497

theorem OMA.solution : OMA.R_oeis_a007497_R2_H4_R1.H1 :=
  ⟨Window7497.size,fun _ h₁ h₂ => Window7497.bridge h₁ h₂⟩
