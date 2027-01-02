import OMAStatements.S_mo_247032_c2

namespace OMA.S_mo_247032_c2_proof

open OMA.S_mo_247032_c2 MeasureTheory Real
open scoped ENNReal NNReal

noncomputable def g : ℝ → ℝ := fun x => Real.log (1 + |x|)

lemma g_cont : Continuous g :=
  Continuous.log (by fun_prop) (fun x => by positivity)

lemma g_nonneg (x : ℝ) : 0 ≤ g x :=
  Real.log_nonneg (by linarith [abs_nonneg x])

lemma g_int_nonneg {a b : ℝ} (hab : 0 ≤ a) (hle : a ≤ b) :
    ∫ x in a..b, (Real.log (1 + b) - Real.log (1 + x)) ≤ b - a := by
  have hF (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t) - t) (Real.log (1 + x)) x := by
    have hpos : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using h1.log hpos.ne'
    have h3 := (h1.mul h2).sub (hasDerivAt_id x)
    refine h3.congr_deriv ?_
    field_simp [hpos.ne']
    ring
  have hlog : ∫ x in a..b, Real.log (1 + x) =
      ((1 + b) * Real.log (1 + b) - b) - ((1 + a) * Real.log (1 + a) - a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x (by rw [Set.uIcc_of_le hle] at hx; linarith [hx.1])) ?_
    exact (ContinuousOn.log (by fun_prop) (fun x hx => by
      rw [Set.uIcc_of_le hle] at hx; linarith [hx.1])).intervalIntegrable
  have hsub : ∫ x in a..b, (Real.log (1 + b) - Real.log (1 + x)) =
      (b - a) * Real.log (1 + b) - ∫ x in a..b, Real.log (1 + x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((ContinuousOn.log (by fun_prop) (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx; linarith [hx.1])).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hsub, hlog]
  have hle_log : Real.log (1 + a) ≤ Real.log (1 + b) :=
    Real.log_le_log (by linarith) (by linarith)
  nlinarith

lemma g_osc_le (a b : ℝ) (hab : a < b) :
    intervalMean (fun x => |g x - intervalMean g a b|) a b ≤ 4 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hg_int : IntervalIntegrable g volume a b := g_cont.intervalIntegrable a b
  -- For any `c`, mean oscillation around `mean` is at most twice mean distance to `c`.
  have htwice (c : ℝ) :
      intervalMean (fun x => |g x - intervalMean g a b|) a b ≤
        2 * intervalMean (fun x => |g x - c|) a b := by
    have hmean_diff : |intervalMean g a b - c| ≤ intervalMean (fun x => |g x - c|) a b := by
      have h1 : intervalMean g a b - c = intervalMean (fun x => g x - c) a b := by
        simp only [intervalMean]
        rw [intervalIntegral.integral_sub hg_int intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_sub]
        field_simp [hba.ne']
      rw [h1, intervalMean, intervalMean, abs_mul, abs_of_pos (inv_pos.mpr hba)]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hab.le)
        (inv_nonneg.mpr hba.le)
    have hpt : ∀ x ∈ Set.uIcc a b,
        |g x - intervalMean g a b| ≤ |g x - c| + |intervalMean g a b - c| := by
      intro x _
      have := abs_add_le (g x - c) (c - intervalMean g a b)
      simpa [sub_add_sub_cancel, abs_sub_comm] using this
    have hi1 : IntervalIntegrable (fun x => |g x - intervalMean g a b|) volume a b :=
      (g_cont.sub continuous_const).abs.intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => |g x - c|) volume a b :=
      (g_cont.sub continuous_const).abs.intervalIntegrable a b
    have hint_le : ∫ x in a..b, |g x - intervalMean g a b| ≤
        ∫ x in a..b, (|g x - c| + |intervalMean g a b - c|) :=
      intervalIntegral.integral_mono_on hab.le hi1 (hi2.add intervalIntegrable_const)
        (fun x hx => hpt x (Set.uIcc_of_le hab.le ▸ hx))
    rw [intervalIntegral.integral_add hi2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hba.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at hmul
    change intervalMean (fun x => |g x - intervalMean g a b|) a b ≤
      intervalMean (fun x => |g x - c|) a b + |intervalMean g a b - c| at hmul
    linarith
  let M : ℝ := max |a| |b|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hbound : ∫ x in a..b, |g x - Real.log (1 + M)| ≤ 2 * (b - a) := by
    have habs_le : ∀ x ∈ Set.Icc a b, |x| ≤ M := by
      intro x hx
      rw [abs_le]
      constructor
      · linarith [neg_abs_le a, le_max_left |a| |b|, hx.1]
      · linarith [le_abs_self b, le_max_right |a| |b|, hx.2]
    have hrew : ∫ x in a..b, |g x - Real.log (1 + M)| =
        ∫ x in a..b, (Real.log (1 + M) - g x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab.le] at hx
      have hle : g x ≤ Real.log (1 + M) :=
        Real.log_le_log (by linarith [abs_nonneg x]) (by linarith [habs_le x hx])
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [hrew]
    by_cases ha0 : 0 ≤ a
    · have hM : M = b := by
        simp only [M, abs_of_nonneg ha0, abs_of_nonneg (ha0.trans hab.le)]
        exact max_eq_right hab.le
      rw [hM]
      have heq : ∫ x in a..b, (Real.log (1 + b) - g x) =
          ∫ x in a..b, (Real.log (1 + b) - Real.log (1 + x)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le hab.le] at hx
        simp [g, abs_of_nonneg (ha0.trans hx.1)]
      rw [heq]
      linarith [g_int_nonneg ha0 hab.le]
    · push Not at ha0
      by_cases hb0 : b ≤ 0
      · have hM : M = -a := by
          simp only [M, abs_of_neg ha0, abs_of_nonpos hb0]
          exact max_eq_left (by linarith)
        rw [hM]
        have hcomp : ∫ x in a..b, (Real.log (1 + -a) - g x) =
            ∫ x in (-b)..(-a), (Real.log (1 + -a) - Real.log (1 + x)) := by
          rw [← intervalIntegral.integral_comp_neg]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hab.le] at hx
          simp [g, abs_of_nonpos (hx.2.trans hb0)]
        rw [hcomp]
        linarith [g_int_nonneg (by linarith : 0 ≤ -b) (by linarith : -b ≤ -a)]
      · push Not at hb0
        have hsplit : ∫ x in a..b, (Real.log (1 + M) - g x) =
            (∫ x in a..0, (Real.log (1 + M) - g x)) + ∫ x in (0 : ℝ)..b, (Real.log (1 + M) - g x) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_const (y := Real.log (1 + M)).sub g_cont).intervalIntegrable (μ := volume) a 0)
            ((continuous_const (y := Real.log (1 + M)).sub g_cont).intervalIntegrable (μ := volume) 0 b)).symm
        rw [hsplit]
        have hleft : ∫ x in a..0, (Real.log (1 + M) - g x) =
            (-a) * (Real.log (1 + M) - Real.log (1 + (-a))) +
              ∫ x in (0 : ℝ)..(-a), (Real.log (1 + (-a)) - Real.log (1 + x)) := by
          have h1 : ∫ x in a..0, (Real.log (1 + M) - g x) =
              ∫ x in (0 : ℝ)..(-a), (Real.log (1 + M) - Real.log (1 + x)) := by
            rw [show (0 : ℝ) = -0 by simp, ← intervalIntegral.integral_comp_neg]
            simp only [neg_zero]
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le (by linarith : a ≤ 0)] at hx
            simp [g, abs_of_nonpos hx.2]
          rw [h1]
          have h2 : (fun x : ℝ => Real.log (1 + M) - Real.log (1 + x)) =
              fun x : ℝ => (Real.log (1 + M) - Real.log (1 + -a)) +
                (Real.log (1 + -a) - Real.log (1 + x)) := by funext x; ring
          have hi : IntervalIntegrable (fun x : ℝ => Real.log (1 + -a) - Real.log (1 + x))
              volume (0 : ℝ) (-a) :=
            (ContinuousOn.sub continuousOn_const (ContinuousOn.log (by fun_prop) (fun x hx => by
              rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ -a)] at hx; linarith [hx.1]))).intervalIntegrable
          rw [h2, intervalIntegral.integral_add intervalIntegrable_const hi,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have hright : ∫ x in (0 : ℝ)..b, (Real.log (1 + M) - g x) =
            b * (Real.log (1 + M) - Real.log (1 + b)) +
              ∫ x in (0 : ℝ)..b, (Real.log (1 + b) - Real.log (1 + x)) := by
          have h1 : ∫ x in (0 : ℝ)..b, (Real.log (1 + M) - g x) =
              ∫ x in (0 : ℝ)..b, (Real.log (1 + M) - Real.log (1 + x)) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [Set.uIcc_of_le hb0.le] at hx
            simp [g, abs_of_nonneg hx.1]
          rw [h1]
          have h2 : (fun x : ℝ => Real.log (1 + M) - Real.log (1 + x)) =
              fun x : ℝ => (Real.log (1 + M) - Real.log (1 + b)) +
                (Real.log (1 + b) - Real.log (1 + x)) := by funext x; ring
          have hi : IntervalIntegrable (fun x : ℝ => Real.log (1 + b) - Real.log (1 + x))
              volume (0 : ℝ) b :=
            (ContinuousOn.sub continuousOn_const (ContinuousOn.log (by fun_prop) (fun x hx => by
              rw [Set.uIcc_of_le hb0.le] at hx; linarith [hx.1]))).intervalIntegrable
          rw [h2, intervalIntegral.integral_add intervalIntegrable_const hi,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        rw [hleft, hright]
        have hia := g_int_nonneg le_rfl (by linarith : (0 : ℝ) ≤ -a)
        have hib := g_int_nonneg le_rfl hb0.le
        have hM_cases : M = -a ∨ M = b := by
          simp only [M, abs_of_neg ha0, abs_of_pos hb0]
          exact max_choice (-a) b
        rcases hM_cases with hMa | hMb
        · rw [hMa, sub_self, mul_zero, zero_add]
          have hlog_le : Real.log (1 + -a) - Real.log (1 + b) ≤ (-a) / (1 + b) := by
            rw [← Real.log_div (by linarith) (by linarith)]
            have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < (1 + -a) / (1 + b))
            have h2 : (1 + -a) / (1 + b) - 1 ≤ (-a) / (1 + b) := by
              rw [div_sub_one (by linarith)]
              exact div_le_div_of_nonneg_right (by linarith) (by linarith)
            linarith
          have hmul : b * (Real.log (1 + -a) - Real.log (1 + b)) ≤ -a := by
            have h1 := mul_le_mul_of_nonneg_left hlog_le hb0.le
            have h2 : b * ((-a) / (1 + b)) ≤ -a := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 + b)]
              nlinarith
            linarith
          linarith
        · rw [hMb, sub_self, mul_zero, zero_add]
          have hlog_le : Real.log (1 + b) - Real.log (1 + -a) ≤ b / (1 + -a) := by
            rw [← Real.log_div (by linarith) (by linarith)]
            have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < (1 + b) / (1 + -a))
            have h2 : (1 + b) / (1 + -a) - 1 ≤ b / (1 + -a) := by
              rw [div_sub_one (by linarith)]
              exact div_le_div_of_nonneg_right (by linarith) (by linarith)
            linarith
          have hmul : (-a) * (Real.log (1 + b) - Real.log (1 + -a)) ≤ b := by
            have h1 := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ -a)
            have h2 : (-a) * (b / (1 + -a)) ≤ b := by
              rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 + -a)]
              nlinarith
            linarith
          linarith
  have hmean_le : intervalMean (fun x => |g x - Real.log (1 + M)|) a b ≤ 2 := by
    rw [intervalMean]
    have := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hba.le)
    rw [← mul_assoc, mul_comm (b - a)⁻¹ 2, mul_assoc, inv_mul_cancel₀ hba.ne', mul_one] at this
    exact this
  linarith [htwice (Real.log (1 + M))]

lemma bmo_g_ne_top : bmo g ≠ ⊤ := by
  have hle : bmo g ≤ ENNReal.ofReal 4 := by
    refine iSup_le fun I => ENNReal.ofReal_le_ofReal (g_osc_le I.1.1 I.1.2 I.2)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

lemma bmo_g_sin_eq_top : bmo (fun x => g x * Real.sin x) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun r hr => ?_
  -- Find `n` so that `log(1 + 2πn) / π > r.toReal`.
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (Real.pi * (r.toReal + 1)))
  let a : ℝ := 2 * Real.pi * (n : ℝ)
  let b : ℝ := a + 2 * Real.pi
  let mid : ℝ := a + Real.pi
  have hab : a < b := by simp only [b]; linarith [Real.pi_pos]
  have hba : b - a = 2 * Real.pi := by simp only [b]; ring
  let h : ℝ → ℝ := fun x => g x * Real.sin x
  let m : ℝ := intervalMean h a b
  have hh_cont : Continuous h := g_cont.mul Real.continuous_sin
  have hlog_ge : ∀ x, a ≤ x → Real.log (1 + a) ≤ g x := by
    intro x hx
    have ha_nn : 0 ≤ a := by positivity
    exact Real.log_le_log (by linarith) (by linarith [le_abs_self x])
  have hint_sin1 : ∫ x in a..mid, Real.sin x = 2 := by
    rw [integral_sin]
    simp only [a, mid]
    have h1 : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi n
    have h2 : Real.cos (2 * Real.pi * (n : ℝ) + Real.pi) = -1 := by
      rw [Real.cos_add_pi, h1]
    rw [h1, h2]
    norm_num
  have hint_sin2 : ∫ x in mid..b, (-Real.sin x) = 2 := by
    rw [intervalIntegral.integral_neg, integral_sin]
    simp only [a, mid, b]
    have h1 : Real.cos (2 * Real.pi * (n : ℝ) + Real.pi) = -1 := by
      rw [Real.cos_add_pi, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi n]
    have h2 : Real.cos (2 * Real.pi * (n : ℝ) + 2 * Real.pi) = 1 := by
      rw [Real.cos_add_two_pi, show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi n]
    rw [h1, h2]
    norm_num
  have hosc_ge : Real.log (1 + a) / Real.pi ≤ intervalMean (fun x => |h x - m|) a b := by
    have hsplit : ∫ x in a..b, |h x - m| =
        (∫ x in a..mid, |h x - m|) + ∫ x in mid..b, |h x - m| :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hh_cont.sub (continuous_const (y := m))).abs.intervalIntegrable (μ := volume) a mid)
        ((hh_cont.sub (continuous_const (y := m))).abs.intervalIntegrable (μ := volume) mid b)).symm
    have hnn1 : 0 ≤ ∫ x in a..mid, |h x - m| :=
      intervalIntegral.integral_nonneg (by simp only [mid]; linarith [Real.pi_pos]) (fun _ _ => abs_nonneg _)
    have hnn2 : 0 ≤ ∫ x in mid..b, |h x - m| :=
      intervalIntegral.integral_nonneg (by simp only [mid, b]; linarith [Real.pi_pos]) (fun _ _ => abs_nonneg _)
    have htot : 2 * Real.log (1 + a) ≤ ∫ x in a..b, |h x - m| := by
      rw [hsplit]
      rcases le_total m 0 with hm | hm
      · have h1 : 2 * Real.log (1 + a) ≤ ∫ x in a..mid, |h x - m| := by
          calc 2 * Real.log (1 + a)
              = ∫ x in a..mid, Real.log (1 + a) * Real.sin x := by
                  rw [intervalIntegral.integral_const_mul, hint_sin1]; ring
            _ ≤ ∫ x in a..mid, |h x - m| := by
                  refine intervalIntegral.integral_mono_on (by simp only [mid]; linarith [Real.pi_pos])
                    ((continuous_const.mul Real.continuous_sin).intervalIntegrable a mid)
                    ((hh_cont.sub continuous_const).abs.intervalIntegrable a mid) fun x hx => ?_
                  have hsin : 0 ≤ Real.sin x := by
                    have hshift : Real.sin x = Real.sin (x - a) := by
                      calc Real.sin x = Real.sin ((x - a) + (n : ℝ) * (2 * Real.pi)) := by
                            congr 1; simp only [a]; ring
                        _ = Real.sin (x - a) := Real.sin_add_nat_mul_two_pi _ _
                    rw [hshift]
                    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by simp only [mid] at hx; linarith [hx.2])
                  have hgx : Real.log (1 + a) ≤ g x := hlog_ge x hx.1
                  have hmul : Real.log (1 + a) * Real.sin x ≤ h x :=
                    mul_le_mul_of_nonneg_right hgx hsin
                  have : h x ≤ |h x - m| := by
                    calc h x ≤ h x - m := by linarith
                      _ ≤ |h x - m| := le_abs_self _
                  linarith
        linarith
      · have h2 : 2 * Real.log (1 + a) ≤ ∫ x in mid..b, |h x - m| := by
          calc 2 * Real.log (1 + a)
              = ∫ x in mid..b, Real.log (1 + a) * (-Real.sin x) := by
                  rw [intervalIntegral.integral_const_mul, hint_sin2]; ring
            _ ≤ ∫ x in mid..b, |h x - m| := by
                  refine intervalIntegral.integral_mono_on (by simp only [mid, b]; linarith [Real.pi_pos])
                    ((continuous_const.mul Real.continuous_sin.neg).intervalIntegrable mid b)
                    ((hh_cont.sub continuous_const).abs.intervalIntegrable mid b) fun x hx => ?_
                  have hsin : 0 ≤ -Real.sin x := by
                    have hshift : -Real.sin x = Real.sin (x - mid) := by
                      calc -Real.sin x = -Real.sin (((x - mid) + Real.pi) + (n : ℝ) * (2 * Real.pi)) := by
                            congr 2; simp only [mid, a]; ring
                        _ = -Real.sin ((x - mid) + Real.pi) := by rw [Real.sin_add_nat_mul_two_pi]
                        _ = Real.sin (x - mid) := by rw [Real.sin_add_pi, neg_neg]
                    rw [hshift]
                    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by simp only [mid, b] at hx; linarith [hx.2])
                  have hgx : Real.log (1 + a) ≤ g x := hlog_ge x (by simp only [mid] at hx; linarith [hx.1, Real.pi_pos])
                  have hmul : Real.log (1 + a) * (-Real.sin x) ≤ -h x := by
                    have := mul_le_mul_of_nonneg_right hgx hsin
                    simpa [h, mul_neg] using this
                  have : -h x ≤ |h x - m| := by
                    calc -h x ≤ -(h x - m) := by linarith
                      _ ≤ |h x - m| := neg_le_abs _
                  linarith
        linarith
    rw [intervalMean, hba]
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
    have heq : (2 * Real.pi)⁻¹ * (2 * Real.log (1 + a)) = Real.log (1 + a) / Real.pi := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hgt : r.toReal < Real.log (1 + a) / Real.pi := by
    have h1 : Real.exp (Real.pi * (r.toReal + 1)) < 1 + a := by
      have : (n : ℝ) ≤ a := by
        simp only [a]
        have : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have h2 : Real.pi * (r.toReal + 1) < Real.log (1 + a) := by
      rw [← Real.log_exp (Real.pi * (r.toReal + 1))]
      exact Real.log_lt_log (Real.exp_pos _) h1
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_pos]
  have hle_iSup : ENNReal.ofReal (intervalMean (fun x => |h x - m|) a b) ≤ bmo h :=
    le_iSup (fun I : {I : ℝ × ℝ // I.1 < I.2} =>
      ENNReal.ofReal (intervalMean (fun x => |h x - intervalMean h I.1.1 I.1.2|) I.1.1 I.1.2))
      ⟨(a, b), hab⟩
  calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr.ne).symm
    _ < ENNReal.ofReal (intervalMean (fun x => |h x - m|) a b) := by
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := r)])).mpr (lt_of_lt_of_le hgt hosc_ge)
    _ ≤ bmo h := hle_iSup

end OMA.S_mo_247032_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032_c2.main) := by
  open OMA.S_mo_247032_c2 OMA.S_mo_247032_c2_proof MeasureTheory in
  have hbdd : BddAbove (Set.range fun x : ℝ => |Real.sin x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact Real.abs_sin_le_one x⟩
  have hkey : ∀ C : NNReal, ¬ (bmo (fun x => g x * Real.sin x) ≤ (C : ENNReal) * bmoNorm g) := by
    intro C hle
    rw [bmo_g_sin_eq_top] at hle
    have hfin : (C : ENNReal) * bmoNorm g ≠ ⊤ := by
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
      exact ENNReal.add_ne_top.mpr ⟨bmo_g_ne_top, ENNReal.ofReal_ne_top⟩
    exact hfin (top_le_iff.mp hle)
  rintro (h | h)
  · obtain ⟨C, hC⟩ := h Real.sin Real.continuous_sin hbdd
    exact hkey C (hC g (g_cont.locallyIntegrable (μ := volume)) bmo_g_ne_top)
  · obtain ⟨C, hC⟩ := h Real.sin Real.lipschitzWith_sin hbdd
    exact hkey C (hC g (g_cont.locallyIntegrable (μ := volume)) bmo_g_ne_top)
