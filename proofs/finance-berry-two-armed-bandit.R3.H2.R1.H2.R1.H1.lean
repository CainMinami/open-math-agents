import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R1

/-!
Berry's two-armed Bernoulli bandit, bounded effective slack.
Source: D. A. Berry (1972), Conjecture B,
https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
The exchange and monotonicity lemmas used below are from R3 by
@JasonZhu314 after @TommyMaHaoKun. The finite-range proof and the
outer history comparison are credited separately below.
-/

namespace BerryWindow

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3
  (exchange symmetric_exchange monotone_gap swap_gap avg_le between_means
   equal_actions lost_one finite_range)


-- Verbatim private helpers from @CainMinami, R3.H2.R1.H2.R1, lines 19–466.
private lemma gap_zero (a b c d : ℝ) :
    pullFirst 0 a b c d - pullSecond 0 a b c d = a / (a + b) - c / (c + d) := by
  simp [pullFirst, pullSecond, value]

private lemma compl_prob_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / (x + y) = y / (x + y) := by
  have hxy : x + y ≠ 0 := by linarith
  field_simp
  ring

/-- Two-horizon single-failure dominance at equal prior means when the second arm
has at most two units more prior mass than the unfailed first arm. -/
private lemma lost_two_close_eq (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a / (a + b) = c / (c + d))
    (hs1 : a + b + 1 < c + d) (hs2 : c + d ≤ a + b + 2) :
    pullFirst 2 a (b + 1) c d - pullSecond 2 a (b + 1) c d ≤ 0 := by
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  have hcross : a * (c + d) = c * (a + b) := (div_eq_div_iff hab.ne' hcd.ne').mp he
  have hfail : pullFirst 1 a (b + 1 + 1) c d - pullSecond 1 a (b + 1 + 1) c d ≤ 0 := by
    apply lost_one a (b + 1) c d ha (by linarith) hc hd
    exact (div_le_div_of_nonneg_left ha.le hab (by linarith)).trans he.le
  rw [show (2 : ℕ) = 1 + 1 from rfl, exchange 1 a (b + 1) c d (by linarith) hcd]
  dsimp only
  rw [max_eq_right hfail, mul_zero, add_zero]
  by_cases hhalf : b ≤ a
  · have hsucc_mean : (a + 1) / (a + 1 + (b + 1)) ≤ c / (c + d) := by
      rw [← he, div_le_div_iff₀ (by linarith) hab]
      nlinarith
    have hsucc_fr := finite_range 1 c d (a + 1) (b + 1) hc hd (by linarith) (by linarith)
      (by linarith) hsucc_mean (by push_cast; linarith)
    have hsucc : pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d ≤ 0 := by
      rw [swap_gap 1 (a + 1) (b + 1) c d]
      linarith
    rw [max_eq_right hsucc, mul_zero]
    have hneg : 0 ≤ c / (c + d) * max (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0 +
        d / (c + d) * max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0 := by
      positivity
    linarith
  · have hhalf : a < b := lt_of_not_ge hhalf
    have hdrop_d : 0 ≤ d / (c + d) *
        max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0 := by
      positivity
    have hstep_ex :
        a / (a + (b + 1)) * max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 -
        (c / (c + d) * max (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0 +
         d / (c + d) * max (-(pullFirst 1 a (b + 1) c (d + 1) - pullSecond 1 a (b + 1) c (d + 1))) 0) ≤
        a / (a + (b + 1)) * max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 -
        c / (c + d) * (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) := by
      have hmax_ge := le_max_left
        (-(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d)) 0
      have hc0 : 0 ≤ c / (c + d) := by positivity
      nlinarith
    refine hstep_ex.trans ?_
    have hp1_eq : a / (a + (b + 1)) = c / (c + d) * ((a + b) / (a + b + 1)) := by
      rw [← he]
      have h1 : a + (b + 1) = a + b + 1 := by ring
      rw [h1]
      field_simp
    -- Lower bound on -(g_1(a, b+1, c+1, d))
    have hng1_eq :
        -(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d) =
          ((c + 1) / (c + d + 1) - a / (a + b + 1)) -
            a / (a + b + 1) * max ((a + 1) / (a + b + 2) - (c + 1) / (c + d + 1)) 0 := by
      rw [exchange 0 a (b + 1) (c + 1) d (by linarith) (by linarith)]
      dsimp only
      simp only [gap_zero]
      have ha2 : a / (a + (b + 1 + 1)) - (c + 1) / (c + 1 + d) ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hc1 : 0 ≤ -(a / (a + (b + 1)) - (c + 1) / (c + 1 + (d + 1))) := by
        rw [neg_sub, sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hc2 : 0 ≤ -(a / (a + (b + 1)) - (c + 1 + 1) / (c + 1 + 1 + d)) := by
        rw [neg_sub, sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      rw [max_eq_right ha2, max_eq_left hc1, max_eq_left hc2, mul_zero, add_zero]
      have hmart_c :
          (c + 1) / (c + 1 + d) * (-(a / (a + (b + 1)) - (c + 1 + 1) / (c + 1 + 1 + d))) +
          d / (c + 1 + d) * (-(a / (a + (b + 1)) - (c + 1) / (c + 1 + (d + 1)))) =
          (c + 1) / (c + d + 1) - a / (a + b + 1) := by
        have h1 : c + 1 + d = c + d + 1 := by ring
        have h2 : c + 1 + 1 + d = c + d + 2 := by ring
        have h3 : c + 1 + (d + 1) = c + d + 2 := by ring
        have h4 : a + (b + 1) = a + b + 1 := by ring
        rw [h1, h2, h3, h4]
        field_simp
        ring
      rw [hmart_c, show a + (b + 1) = a + b + 1 by ring,
        show a + 1 + (b + 1) = a + b + 2 by ring,
        show c + 1 + d = c + d + 1 by ring]
      ring
    -- Monotonicity in (c+1)/(c+d+1) >= (a*(a+b+3)+b)/((a+b)*(a+b+3))
    set p2m := (a * (a + b + 3) + b) / ((a + b) * (a + b + 3))
    have hp2_ge : p2m ≤ (c + 1) / (c + d + 1) := by
      dsimp only [p2m]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hbd : b * (c + d) = d * (a + b) := by nlinarith
      nlinarith
    have hng1_lb :
        (p2m - a / (a + b + 1)) - a / (a + b + 1) * max ((a + 1) / (a + b + 2) - p2m) 0 ≤
          -(pullFirst 1 a (b + 1) (c + 1) d - pullSecond 1 a (b + 1) (c + 1) d) := by
      rw [hng1_eq]
      have hmax_le : max ((a + 1) / (a + b + 2) - (c + 1) / (c + d + 1)) 0 ≤
          max ((a + 1) / (a + b + 2) - p2m) 0 :=
        max_le_max_right 0 (by linarith)
      have ha1pos : 0 ≤ a / (a + b + 1) := by positivity
      nlinarith
    -- Upper bound on g_1(a+1, b+1, c, d)
    have hg1_ub :
        pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d ≤
          (a + 1) / (a + b + 2) * ((a + 2) / (a + b + 3) - a / (a + b)) +
          (b + 1) / (a + b + 2) * max ((a + 1) / (a + b + 3) - a / (a + b)) 0 := by
      rw [exchange 0 (a + 1) (b + 1) c d (by linarith) hcd]
      dsimp only
      simp only [gap_zero, ← he]
      have hpos_a2 : 0 ≤ (a + 1 + 1) / (a + 1 + 1 + (b + 1)) - a / (a + b) := by
        rw [sub_nonneg, div_le_div_iff₀ hab (by linarith)]
        nlinarith
      rw [max_eq_left hpos_a2,
        show a + 1 + (b + 1) = a + b + 2 by ring,
        show a + 1 + 1 = a + 2 by ring,
        show a + 2 + (b + 1) = a + b + 3 by ring,
        show a + 1 + (b + 1 + 1) = a + b + 3 by ring]
      exact sub_le_self _ (by positivity)
    -- Reduce to showing ((a+b)/(a+b+1)) * U <= (p2m - a/(a+b+1)) - a/(a+b+1) * max((a+1)/(a+b+2) - p2m, 0)
    set U := (a + 1) / (a + b + 2) * ((a + 2) / (a + b + 3) - a / (a + b)) +
      (b + 1) / (a + b + 2) * max ((a + 1) / (a + b + 3) - a / (a + b)) 0
    have hU_nn : 0 ≤ U := by
      dsimp only [U]
      have h1 : 0 ≤ (a + 2) / (a + b + 3) - a / (a + b) := by
        rw [sub_nonneg, div_le_div_iff₀ hab (by linarith)]
        nlinarith
      have h2 : 0 ≤ max ((a + 1) / (a + b + 3) - a / (a + b)) 0 := le_max_right _ _
      positivity
    have hmax_g1 : max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 ≤ U :=
      max_le hg1_ub hU_nn
    suffices hcore :
        (a + b) / (a + b + 1) * U ≤
          (p2m - a / (a + b + 1)) - a / (a + b + 1) * max ((a + 1) / (a + b + 2) - p2m) 0 by
      rw [hp1_eq]
      have hc0 : 0 ≤ c / (c + d) := by positivity
      have ha0 : 0 ≤ (a + b) / (a + b + 1) := by positivity
      have hstep1 :
          (a + b) / (a + b + 1) *
            max (pullFirst 1 (a + 1) (b + 1) c d - pullSecond 1 (a + 1) (b + 1) c d) 0 ≤
          (a + b) / (a + b + 1) * U :=
        mul_le_mul_of_nonneg_left hmax_g1 ha0
      have hstep2 := mul_le_mul_of_nonneg_left (hstep1.trans (hcore.trans hng1_lb)) hc0
      rw [← mul_assoc] at hstep2
      linarith
    have hden : 0 < (a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3) := by positivity
    -- Split on the two max terms: 2*a <= b vs b < 2*a, and (a+1)/(a+b+2) <= p2m vs >
    rcases le_or_gt (a / (a + b)) ((a + 1) / (a + b + 3)) with hA | hB
    · have hU_eq : U = (b - a) / ((a + b) * (a + b + 2)) := by
        dsimp only [U]
        rw [max_eq_left (sub_nonneg.mpr hA)]
        field_simp
        ring
      rw [hU_eq]
      rcases le_or_gt ((a + 1) / (a + b + 2)) p2m with hm0 | hm1
      · rw [max_eq_right (sub_nonpos.mpr hm0), mul_zero, sub_zero]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1)) -
              (a + b) / (a + b + 1) * ((b - a) / ((a + b) * (a + b + 2))) =
            (2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a * b ^ 2 + 8 * a ^ 2 + 8 * a * b + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 * a ^ 3 + 4 * a ^ 2 * b + 2 * a * b ^ 2 + 8 * a ^ 2 + 8 * a * b + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hm1.le)]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1) -
              a / (a + b + 1) * ((a + 1) / (a + b + 2) - (a * (a + b + 3) + b) / ((a + b) * (a + b + 3)))) -
              (a + b) / (a + b + 1) * ((b - a) / ((a + b) * (a + b + 2))) =
            (3 * a ^ 3 + 5 * a ^ 2 * b + 2 * a * b ^ 2 + 11 * a ^ 2 + 7 * a * b + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (3 * a ^ 3 + 5 * a ^ 2 * b + 2 * a * b ^ 2 + 11 * a ^ 2 + 7 * a * b + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
    · have hU_eq : U = (a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3))) := by
        dsimp only [U]
        rw [max_eq_right (sub_nonpos.mpr hB.le), mul_zero, add_zero]
        field_simp
        ring
      rw [hU_eq]
      rcases le_or_gt ((a + 1) / (a + b + 2)) p2m with hm0 | hm1
      · rw [max_eq_right (sub_nonpos.mpr hm0), mul_zero, sub_zero]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1)) -
              (a + b) / (a + b + 1) * ((a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3)))) =
            (2 * a ^ 3 + 2 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 6 * a ^ 2 + 7 * a * b + b ^ 2 + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (2 * a ^ 3 + 2 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 6 * a ^ 2 + 7 * a * b + b ^ 2 + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hm1.le)]
        dsimp only [p2m]
        have hdiff :
            ((a * (a + b + 3) + b) / ((a + b) * (a + b + 3)) - a / (a + b + 1) -
              a / (a + b + 1) * ((a + 1) / (a + b + 2) - (a * (a + b + 3) + b) / ((a + b) * (a + b + 3)))) -
              (a + b) / (a + b + 1) * ((a + 1) / (a + b + 2) * ((2 * b - a) / ((a + b) * (a + b + 3)))) =
            (3 * a ^ 3 + 3 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 9 * a ^ 2 + 6 * a * b + b ^ 2 + 6 * a + 2 * b) /
              ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by
          field_simp
          ring
        have hnn : 0 ≤ (3 * a ^ 3 + 3 * a ^ 2 * b + a * b ^ 2 + b ^ 3 + 9 * a ^ 2 + 6 * a * b + b ^ 2 + 6 * a + 2 * b) /
            ((a + b) * (a + b + 1) * (a + b + 2) * (a + b + 3)) := by positivity
        linarith

/-- Two-horizon single-failure dominance whenever the opponent has at least the
prior mean and at most two units more prior mass than the unfailed arm. -/
private lemma lost_two_close (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a / (a + b) ≤ c / (c + d)) (hs : c + d ≤ a + b + 2) :
    pullFirst 2 a (b + 1) c d - pullSecond 2 a (b + 1) c d ≤ 0 := by
  rcases le_or_gt (c + d) (a + b + 1) with hle | hgt
  · have hfr := finite_range 2 c d a (b + 1) hc hd ha (by linarith)
      (by linarith) ((div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)).trans hm)
      (by push_cast; linarith)
    rw [swap_gap 2 a (b + 1) c d]
    linarith
  · have hab : 0 < a + b := by linarith
    have hcd : 0 < c + d := by linarith
    let c' := a / (a + b) * (c + d)
    let d' := b / (a + b) * (c + d)
    have hc' : 0 < c' := by unfold c'; positivity
    have hd' : 0 < d' := by unfold d'; positivity
    have hsum : c' + d' = c + d := by unfold c' d'; field_simp
    have hcc' : c' ≤ c := by
      unfold c'
      exact (le_div_iff₀ hcd).mp hm
    have heq' : a / (a + b) = c' / (c' + d') := by
      rw [hsum]
      unfold c'
      exact (mul_div_cancel_right₀ _ hcd.ne').symm
    have hmono := monotone_gap 2 c' d' c d a (b + 1) hc' hd ha (by linarith) hcc' (by linarith)
    have hbase := lost_two_close_eq a b c' d' ha hb hc' hd' heq' (by linarith) (by linarith)
    rw [swap_gap 2 c' d' a (b + 1), swap_gap 2 c d a (b + 1)] at hmono
    linarith

private lemma mean_ge_of_counts {a0 b0 c0 d0 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (j l : ℕ)
    (hjl : (l : ℝ) * c0 ≤ (j : ℝ) * d0) :
    c0 / (c0 + d0) ≤ (a0 + (j : ℝ)) / (a0 + (j : ℝ) + (b0 + (l : ℝ))) := by
  have hcross : a0 * (c0 + d0) = c0 * (a0 + b0) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma mean_lt_of_drop {c0 d0 : ℝ}
    (hc0 : 0 < c0) (hd0 : 0 < d0) (j l : ℕ)
    (hdrop : (j : ℝ) * d0 < ((l : ℝ) + 1) * c0) :
    (c0 + (j : ℝ)) / (c0 + (j : ℝ) + (d0 + (l : ℝ) + 1)) ≤ c0 / (c0 + d0) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma between_means_counts {a0 b0 c0 d0 : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0) (j l : ℕ)
    (hjl : (l : ℝ) * c0 ≤ (j : ℝ) * d0) :
    (c0 + (j : ℝ)) / (c0 + (j : ℝ) + (d0 + (l : ℝ))) ≤
      (a0 + (j : ℝ)) / (a0 + (j : ℝ) + (b0 + (l : ℝ))) := by
  have hcross : a0 * (c0 + d0) = c0 * (a0 + b0) :=
    (div_eq_div_iff (by linarith) (by linarith)).mp he
  have hu : 0 < c0 - a0 := by nlinarith
  have hv : 0 < d0 - b0 := by nlinarith
  have huv : (c0 - a0) / ((c0 - a0) + (d0 - b0)) = c0 / (c0 + d0) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linarith
  have hbm := between_means (a := a0 + (j : ℝ)) (b := b0 + (l : ℝ)) (u := c0 - a0) (v := d0 - b0)
    (by positivity) (by positivity) hu hv
    (by rw [huv]; exact mean_ge_of_counts ha0 hb0 hc0 hd0 he j l hjl)
  have h1 : a0 + (j : ℝ) + (c0 - a0) = c0 + (j : ℝ) := by ring
  have h2 : b0 + (l : ℝ) + (d0 - b0) = d0 + (l : ℝ) := by ring
  rw [h1, h2] at hbm
  exact hbm.2

/-- History comparison for the extended finite-range slab a0 + b0 + (k + 1) <= c0 + d0 + 5. -/
private lemma compare_histories_fr5 (k : ℕ) (a0 b0 c0 d0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (hk : (k : ℝ) + (a0 + b0) ≤ (c0 + d0) + 4) :
    ∀ (m j1 l1 j2 l2 : ℕ), j1 + l1 + j2 + l2 + m ≤ k + 1 →
      (l1 : ℝ) * c0 ≤ (j1 : ℝ) * d0 →
      (l2 : ℝ) * c0 ≤ (j2 : ℝ) * d0 →
      pullFirst m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) -
        pullSecond m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) ≤
      pullFirst m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) -
        pullSecond m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) := by
  have hfail_zero : ∀ (n jf lf jo lo : ℕ), jf + lf + jo + lo + n ≤ k →
      (lf : ℝ) * c0 ≤ (jf : ℝ) * d0 →
      (jf : ℝ) * d0 < ((lf : ℝ) + 1) * c0 →
      (lo : ℝ) * c0 ≤ (jo : ℝ) * d0 →
      pullFirst n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) -
        pullSecond n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) ≤ 0 := by
    intro n jf lf jo lo hsum hlf hdrop hlo
    have hlow : (c0 + (jf : ℝ)) / (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1)) ≤
        (a0 + (jo : ℝ)) / (a0 + (jo : ℝ) + (b0 + (lo : ℝ))) :=
      (mean_lt_of_drop hc0 hd0 jf lf hdrop).trans
        (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
    rcases le_or_gt (a0 + (jo : ℝ) + (b0 + (lo : ℝ)))
        (c0 + (jf : ℝ) + (d0 + (lf : ℝ) + 1)) with hord | hord
    · have hsum_r : (jf : ℝ) + (lf : ℝ) + (jo : ℝ) + (lo : ℝ) + (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hsum
      have hfr := finite_range n (a0 + (jo : ℝ)) (b0 + (lo : ℝ))
        (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hord hlow (by linarith)
      rw [swap_gap n (c0 + (jf : ℝ)) (d0 + (lf : ℝ) + 1) (a0 + (jo : ℝ)) (b0 + (lo : ℝ))]
      linarith
    · have hsum_r : (jf : ℝ) + (lf : ℝ) + (jo : ℝ) + (lo : ℝ) + (n : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hsum
      have hsmall_r : ((2 * (jf + lf) + n : ℕ) : ℝ) < 3 := by
        push_cast
        linarith
      have hsmall : 2 * (jf + lf) + n < 3 := by exact_mod_cast hsmall_r
      rcases (show n = 0 ∨ (jf = 0 ∧ lf = 0 ∧ n = 1) ∨ (jf = 0 ∧ lf = 0 ∧ n = 2) by omega) with
        rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa [gap_zero] using sub_nonpos.mpr hlow
      · simp only [Nat.cast_zero, add_zero]
        exact lost_one c0 d0 (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) hc0 hd0 (by positivity) (by positivity)
          (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo)
      · simp only [Nat.cast_zero, add_zero]
        exact lost_two_close c0 d0 (a0 + (jo : ℝ)) (b0 + (lo : ℝ)) hc0 hd0 (by positivity) (by positivity)
          (mean_ge_of_counts ha0 hb0 hc0 hd0 he jo lo hlo) (by push_cast at hsum_r; linarith)
  intro m
  induction m with
  | zero =>
    intro j1 l1 j2 l2 _ h1 h2
    simp only [gap_zero]
    exact sub_le_sub
      (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
  | succ n ih =>
    intro j1 l1 j2 l2 hsum h1 h2
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      · have hs1 : c0 + (j1 : ℝ) + 1 = c0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j1 : ℝ) + 1 = a0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j1 + 1) l1 j2 l2 (by omega)
          (by push_cast; linarith) h2)
      · by_cases hstay : ((l1 + 1 : ℕ) : ℝ) * c0 ≤ (j1 : ℝ) * d0
        · have hf1 : d0 + (l1 : ℝ) + 1 = d0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l1 : ℝ) + 1 = b0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j1 (l1 + 1) j2 l2 (by omega) hstay h2)
        · have hstay : (j1 : ℝ) * d0 < ((l1 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := hfail_zero n j1 l1 j2 l2 (by omega) h1 hstay h2
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
      · have hs1 : c0 + (j2 : ℝ) + 1 = c0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j2 : ℝ) + 1 = a0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j2 + 1) l2 j1 l1 (by omega)
          (by push_cast; linarith) h1)
      · by_cases hstay : ((l2 + 1 : ℕ) : ℝ) * c0 ≤ (j2 : ℝ) * d0
        · have hf1 : d0 + (l2 : ℝ) + 1 = d0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l2 : ℝ) + 1 = b0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j2 (l2 + 1) j1 l1 (by omega) hstay h1)
        · have hstay : (j2 : ℝ) * d0 < ((l2 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := hfail_zero n j2 l2 j1 l1 (by omega) h2 hstay h1
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))

/-- Berry's conjecture up to and including 6 plus the concentration gap (n <= t - s + 5). -/
private lemma finite_range_5 (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b ≤ c + d) (hm : c / (c + d) ≤ a / (a + b))
    (hr : a + b + (n : ℝ) ≤ c + d + 5) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  rcases le_or_gt (a + b + (n : ℝ)) (c + d + 4) with h4 | h4
  · exact finite_range n a b c d ha hb hc hd hs hm h4
  have hab : 0 < a + b := by linarith
  have hcd : 0 < c + d := by linarith
  let x := c / (c + d) * (a + b)
  let y := d / (c + d) * (a + b)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x + y = a + b := by unfold x y; field_simp
  have hxa : x ≤ a := (le_div_iff₀ hab).mp hm
  have hmono := monotone_gap n x y a b c d hx hb hc hd hxa (by linarith)
  suffices key : pullSecond n x y c d ≤ pullFirst n x y c d by linarith
  rcases hs.eq_or_lt with eq | lt
  · have ex : x = c := by unfold x; rw [eq, div_mul_cancel₀ _ hcd.ne']
    have ey : y = d := by linarith
    rw [ex, ey, equal_actions]
  have same : x / (x + y) = c / (c + d) := by
    rw [hxy]
    exact mul_div_cancel_right₀ _ hab.ne'
  cases n with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h4
    linarith
  | succ k =>
    rw [Nat.cast_succ] at hr
    have hk4 : (k : ℝ) + (x + y) ≤ (c + d) + 4 := by linarith
    have hstop : pullFirst k c (d + 1) x y - pullSecond k c (d + 1) x y ≤ 0 := by
      have hfr := finite_range k x y c (d + 1) hx hy hc (by linarith) (by linarith)
        ((div_le_div_of_nonneg_left hc.le hcd (by linarith)).trans same.symm.le) (by linarith)
      rw [swap_gap k c (d + 1) x y]
      linarith
    have hcomp := compare_histories_fr5 k x y c d hx hy hc hd same (by linarith) hk4
      k 1 0 0 0 (by omega) (by norm_num; positivity) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hcomp
    rw [← sub_nonneg, symmetric_exchange k x y c d (by positivity) (by positivity)]
    dsimp only
    rw [max_eq_right hstop, mul_zero, add_zero, same]
    have h1 : 0 ≤ (1 - c / (c + d)) *
        max (pullFirst k x (y + 1) c d - pullSecond k x (y + 1) c d) 0 := by
      rw [compl_prob_eq hc hd]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    have h2 : c / (c + d) *
        max (pullFirst k (c + 1) d x y - pullSecond k (c + 1) d x y) 0 ≤
        c / (c + d) *
        max (pullFirst k (x + 1) y c d - pullSecond k (x + 1) y c d) 0 :=
      mul_le_mul_of_nonneg_left (max_le_max_right _ hcomp) (by positivity)
    linarith


/-- Posterior mean after i successes and j failures. -/
noncomputable def meanAt (a b : ℝ) (i j : ℕ) : ℝ :=
  (a + i) / (a + i + (b + j))

/-- The signed mean difference has a common lower bound with the terminal
denominator. The numerator may be negative only at full depth. -/
lemma signed_floor {a b c d D : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a ≤ c) (hm : 1 ≤ c*b - a*d)
    (hD : d - b ≤ D)
    (hi : ∀ i : ℕ, i < N → (i : ℝ) * D ≤ 1)
    (i j : ℕ) (ht : i+j ≤ N) :
    (1 - (i : ℝ)*D) / ((a+b+N)*(c+d+N)) ≤ meanAt c d i j - meanAt a b i j := by
  unfold meanAt
  have h1 : 0 < a + i + (b + j) := by positivity
  have h2 : 0 < c + i + (d + j) := by positivity
  rw [div_sub_div _ _ h2.ne' h1.ne']
  have hnum : 1 - (i : ℝ)*D ≤
      (c + i)*(a + i + (b + j)) - (c + i + (d + j))*(a + i) := by
    linarith only [hm, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg i),
      mul_le_mul_of_nonneg_left hac (Nat.cast_nonneg j)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hnum (by positivity))
  rcases lt_or_eq_of_le ht with hlt | heq
  · have ht' : (i : ℝ) + j ≤ N := by exact_mod_cast ht
    refine div_le_div_of_nonneg_left (sub_nonneg.mpr (hi i (by omega))) (by positivity) ?_
    rw [mul_comm (c + i + (d + j))]
    exact mul_le_mul (by linarith only [ht']) (by linarith only [ht']) h2.le (by positivity)
  · subst N
    push_cast
    apply le_of_eq
    congr 1
    ring

/-- A paired terminal comparison. The last sample can reverse one
posterior ordering, but the two differences still sum to a nonnegative value. -/
lemma paired_bounds {a b c d D : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a ≤ c) (hm : 1 ≤ c*b - a*d)
    (hD : d - b ≤ D) (hD0 : 0 ≤ D)
    (hi : ∀ i : ℕ, i < N → (i : ℝ) * D ≤ 1)
    (he : (N : ℝ)*D ≤ 2) :
    (∀ i j : ℕ, i+j < N → meanAt a b i j ≤ meanAt c d i j) ∧
    (∀ i j k l : ℕ, i+j+k+l ≤ N →
      meanAt a b i j - meanAt c d k l ≤ meanAt c d i j - meanAt a b k l) := by
  have h := signed_floor ha hb hc hd hac hm hD hi
  constructor
  · intro i j hij
    exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (hi i (by omega)))
      (by positivity)).trans (h i j hij.le))
  · intro i j k l htot
    have hik : (i : ℝ) + k ≤ N := by exact_mod_cast (show i+k ≤ N by omega)
    have hsum : 0 ≤ (1 - (i : ℝ)*D) / ((a+b+N)*(c+d+N)) +
        (1 - (k : ℝ)*D) / ((a+b+N)*(c+d+N)) := by
      rw [← add_div]
      exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_right hik hD0, he]) (by positivity)
    linarith only [hsum, h i j (by omega), h k l (by omega)]


/-- Bellman exchange requires individual mean ordering at interior nodes.
At the terminal nodes only a comparison of differences is needed. -/
lemma paired_compare {a b c d : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hp : ∀ i j : ℕ, i+j < N → meanAt a b i j ≤ meanAt c d i j)
    (hend : ∀ i j k l : ℕ, i+j+k+l ≤ N →
      meanAt a b i j - meanAt c d k l ≤ meanAt c d i j - meanAt a b k l)
    (m : ℕ) :
    ∀ i j k l : ℕ, i+j+k+l+m ≤ N →
      pullFirst m (a+i) (b+j) (c+k) (d+l) - pullSecond m (a+i) (b+j) (c+k) (d+l) ≤
      pullFirst m (c+i) (d+j) (a+k) (b+l) - pullSecond m (c+i) (d+j) (a+k) (b+l) := by
  induction m with
  | zero =>
    intro i j k l ht
    simpa [meanAt, pullFirst, pullSecond, value] using hend i j k l (by omega)
  | succ n ih =>
    intro i j k l ht
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (hp i j (by omega))
      · apply max_le_max_right
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using ih (i+1) j k l (by omega)
      · apply max_le_max_right
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using ih i (j+1) k l (by omega)
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (hp k l (by omega))
      · apply max_le_max_right
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using ih (k+1) l i j (by omega)
      · apply max_le_max_right
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using ih k (l+1) i j (by omega)
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))

theorem separated {a b c d D : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a ≤ c) (hm : 1 ≤ c*b - a*d)
    (hD : d - b ≤ D) (hD0 : 0 ≤ D)
    (hi : ∀ i : ℕ, i < N → (i : ℝ) * D ≤ 1)
    (he : (N : ℝ)*D ≤ 2) :
    pullFirst N a b c d - pullSecond N a b c d ≤ 0 := by
  obtain ⟨hp,hend⟩ := paired_bounds ha hb hc hd hac hm hD hD0 hi he
  have h := paired_compare ha hb hc hd hp hend N 0 0 0 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at h
  rw [swap_gap N c d a b] at h
  linarith only [h]


/-- Numeric consequences of the effective slack bound at a crossing.
Here u and v are the observed lengths including the crossing failure,
and q is the common prior failure probability. -/
lemma crossing_budget {u v q k s t w : ℝ} {n : ℕ}
    (hu : 1 ≤ u) (hq : 0 < q) (hq1 : q ≤ 1)
    (ht : u + v + n ≤ k + 1)
    (hs : (k + s - t - 2)*q ≤ 2)
    (hc : 1 ≤ (u+1)*q)
    (hw : w ≤ (s + v - t)*q - 1) :
    s + v + n ≤ t + u + 5 ∧
    (∀ i : ℕ, i < n → (i : ℝ) * max w 0 ≤ 1) ∧
    (n : ℝ)*max w 0 ≤ 2 := by
  have htq := mul_le_mul_of_nonneg_right ht hq.le
  have hd : w ≤ 1 + (3-u-(n:ℝ))*q := by linarith only [htq,hs,hw]
  refine ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hq
    linarith only [htq,hs,hc]
  have hn0 : 0 ≤ max w 0 := le_max_right _ _
  by_cases h4 : 4 ≤ (n:ℝ)
  · have hz : w ≤ 0 := by linarith only [hd,hc,mul_le_mul_of_nonneg_right h4 hq.le]
    rw [max_eq_right hz]
    simp
  have hn : n < 4 := by exact_mod_cast lt_of_not_ge h4
  have huq := mul_le_mul_of_nonneg_right hu hq.le
  interval_cases n
  · simp
  · have h : max w 0 ≤ 2 := max_le (by norm_num at hd; linarith) (by norm_num)
    constructor
    · intro i hi
      rw [show i = 0 by omega]; norm_num
    · simpa using h
  · have h : max w 0 ≤ 1 := max_le (by norm_num at hd; linarith) (by norm_num)
    constructor
    · intro i hi
      have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
      exact (mul_le_mul_of_nonneg_right hi' hn0).trans (by simpa using h)
    · norm_num only [Nat.cast_ofNat]; linarith
  · have h : max w 0 ≤ 1/2 := max_le (by norm_num at hd; linarith) (by norm_num)
    constructor
    · intro i hi
      have hi' : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 by omega)
      exact (mul_le_mul_of_nonneg_right hi' hn0).trans (by linarith)
    · norm_num only [Nat.cast_ofNat]; linarith

/-- Opposite sides of the same reference mean force a strict integer
determinant between the two observed histories. -/
lemma crossing_det {a b c d : ℝ} {j l o m : ℕ}
    (ha : 0 < a) (hc : 0 < c)
    (he : a*d = c*b)
    (hv : 0 < o+m)
    (hl : (j:ℝ)*d < (l:ℝ)*c)
    (hm : (m:ℝ)*c ≤ (o:ℝ)*d) :
    1 ≤ (a + o)*(d + l) - (c + j)*(b + m) := by
  have ho : 0 < o := by
    by_contra! hn
    have ho0 : o = 0 := by omega
    have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [ho0,Nat.cast_zero,zero_mul] at hm
    exact (not_lt_of_ge hm) (mul_pos hmp hc)
  have hot : 0 < (o:ℝ) := by exact_mod_cast ho
  have hlt : j*m < o*l := by
    have h1 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have h2 := mul_lt_mul_of_pos_left hl hot
    have h3 : (j:ℝ)*m < (o:ℝ)*l := by
      apply lt_of_mul_lt_mul_right _ hc.le
      linarith only [h1,h2]
    exact_mod_cast h3
  have hgap : (j:ℝ)*m + 1 ≤ (o:ℝ)*l := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hal : (j:ℝ)*b < (l:ℝ)*a := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [mul_lt_mul_of_pos_right hl ha, congrArg (fun x : ℝ => x*j) he]
  linarith only [he,hal,hm,hgap]


/-- At the last history strictly below the common mean, either the
opponent has lower concentration (use the existing five-step bound),
or the integer determinant controls the entire exchange recursion. -/
lemma last_below {k : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b) = c/(c+d)) (hs : a+b < c+d)
    (hsl : ((k:ℝ) + (a+b) - (c+d) - 2)*d ≤ 2*(c+d))
    (n j l o m : ℕ)
    (hl : 1 ≤ l) (ht : j+l+o+m+n ≤ k+1)
    (hdrop : (j:ℝ)*d < (l:ℝ)*c)
    (hopp : (m:ℝ)*c ≤ (o:ℝ)*d)
    (hnext : (l:ℝ)*c ≤ ((j:ℝ)+1)*d) :
    pullFirst n (c+j) (d+l) (a+o) (b+m) -
      pullSecond n (c+j) (d+l) (a+o) (b+m) ≤ 0 := by
  have hcross : a*d = c*b := by
    have h := (div_eq_div_iff (by positivity : a+b ≠ 0) (by positivity : c+d ≠ 0)).mp he
    linarith only [h]
  have hpos : 0 < c+d := by positivity
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have htime : ((j:ℝ)+l) + ((o:ℝ)+m) + n ≤ (k:ℝ)+1 := by
    exact_mod_cast (show j+l+(o+m)+n ≤ k+1 by omega)
  have hq : d/(c+d) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hnext' : 1 ≤ ((j:ℝ)+l+1)*(d/(c+d)) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    linarith only [hnext, mul_le_mul_of_nonneg_right hl' hpos.le]
  have hsl' : ((k:ℝ) + (a+b) - (c+d) - 2)*(d/(c+d)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    exact hsl
  have hw : b+m-(d+l) ≤ (a+b+((o:ℝ)+m)-(c+d))*(d/(c+d))-1 := by
    rw [← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ hpos]
    linarith only [hcross,hopp,mul_le_mul_of_nonneg_right hl' hpos.le]
  obtain ⟨hclose,hi,hend⟩ := crossing_budget (by linarith : (1:ℝ) ≤ j+(l:ℝ))
    (by positivity) hq htime hsl' hnext' hw
  rcases le_or_gt (a+o+(b+m)) (c+j+(d+l)) with hord | hord
  · have hmean : (c+j)/(c+j+(d+l)) ≤ (a+o)/(a+o+(b+m)) := by
      refine le_trans ?_ (mean_ge_of_counts ha hb hc hd he o m hopp)
      rw [div_le_div_iff₀ (by positivity) hpos]
      linarith only [hdrop]
    rw [swap_gap]
    exact neg_nonpos.mpr (sub_nonneg.mpr (finite_range_5 n _ _ _ _
      (by positivity) (by positivity) (by positivity) (by positivity) hord hmean
        (by linarith only [hclose])))
  · have hv : 0 < o+m := by
      by_contra! h0
      have ho : o = 0 := by omega
      have hm : m = 0 := by omega
      rw [ho,hm,Nat.cast_zero] at hord
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hm := crossing_det ha hc hcross hv hdrop hopp
    have hac : c+j ≤ a+o := by
      by_contra! h
      linarith only [hm,mul_lt_mul_of_pos_left hord (by positivity : 0 < c+(j:ℝ)),
        mul_lt_mul_of_pos_right h (by positivity : 0 < c+j+(d+(l:ℝ)))]
    exact separated (by positivity) (by positivity) (by positivity) (by positivity)
      hac hm (le_max_left _ _) (le_max_right _ _) hi hend


/-- A success is the best possible update for the failed arm. If even
that advantage is nonpositive, both first-arm terms vanish. -/
lemma step_back {n : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw : pullFirst n (a+1) b c d - pullSecond n (a+1) b c d ≤ 0) :
    pullFirst (n+1) a b c d - pullSecond (n+1) a b c d ≤ 0 := by
  have hf := (monotone_gap n a (b+1) (a+1) b c d ha hb hc hd
    (by linarith) (by linarith)).trans hw
  rw [symmetric_exchange n a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_right hw, max_eq_right hf, mul_zero, mul_zero, add_zero, zero_sub]
  have hp : 0 ≤ 1 - c / (c+d) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  apply neg_nonpos.mpr
  exact add_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
    (mul_nonneg hp (le_max_right _ _))

/-- Starting below the common mean after a failure, follow successes
until the next one would reach the mean or the horizon runs out. -/
lemma below {k : ℕ} {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b) = c/(c+d)) (hs : a+b < c+d)
    (hsl : ((k:ℝ) + (a+b) - (c+d) - 2)*d ≤ 2*(c+d))
    (n j l o m : ℕ)
    (hl : 1 ≤ l) (ht : j+l+o+m+n ≤ k+1)
    (hdrop : (j:ℝ)*d < (l:ℝ)*c)
    (hopp : (m:ℝ)*c ≤ (o:ℝ)*d) :
    pullFirst n (c+j) (d+l) (a+o) (b+m) -
      pullSecond n (c+j) (d+l) (a+o) (b+m) ≤ 0 := by
  induction n generalizing j with
  | zero =>
    rw [gap_zero, sub_nonpos]
    refine le_trans ?_ (mean_ge_of_counts ha hb hc hd he o m hopp)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hdrop]
  | succ n ih =>
    rcases le_or_gt ((l:ℝ)*c) (((j:ℝ)+1)*d) with hnext | hnext
    · exact last_below ha hb hc hd he hs hsl _ _ _ _ _ hl ht hdrop hopp hnext
    · apply step_back (by positivity) (by positivity) (by positivity) (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        ih (j+1) (by omega) (by push_cast; exact hnext)

lemma failure_node (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b) = c/(c+d)) (hs : a+b < c+d)
    (hsl : ((k:ℝ) + (a+b) - (c+d) - 2)*d ≤ 2*(c+d))
    (n j l o m : ℕ)
    (ht : j+l+o+m+n ≤ k)
    (hdrop : (j:ℝ)*d < ((l:ℝ)+1)*c)
    (hopp : (m:ℝ)*c ≤ (o:ℝ)*d) :
    pullFirst n (c+j) (d+l+1) (a+o) (b+m) -
      pullSecond n (c+j) (d+l+1) (a+o) (b+m) ≤ 0 := by
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
    below ha hb hc hd he hs hsl n j (l+1) o m (by omega) (by omega)
      (by push_cast; exact hdrop) hopp


-- Adapted from @CainMinami, reduction R3.H2.R1.H2.R1 lines 776–848.
-- Here only the effective slack hypothesis is needed, by failure_node.
private lemma compare_window (k : ℕ) (a0 b0 c0 d0 : ℝ)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0) (hd0 : 0 < d0)
    (he : a0 / (a0 + b0) = c0 / (c0 + d0)) (hs : a0 + b0 < c0 + d0)
    (hcond : ((k : ℝ) + (a0 + b0) - (c0 + d0) - 2) * d0 ≤ 2 * (c0 + d0)) :
    ∀ (m j1 l1 j2 l2 : ℕ), j1 + l1 + j2 + l2 + m ≤ k + 1 →
      (l1 : ℝ) * c0 ≤ (j1 : ℝ) * d0 →
      (l2 : ℝ) * c0 ≤ (j2 : ℝ) * d0 →
      pullFirst m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) -
        pullSecond m (c0 + (j1 : ℝ)) (d0 + (l1 : ℝ)) (a0 + (j2 : ℝ)) (b0 + (l2 : ℝ)) ≤
      pullFirst m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) -
        pullSecond m (a0 + (j1 : ℝ)) (b0 + (l1 : ℝ)) (c0 + (j2 : ℝ)) (d0 + (l2 : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro j1 l1 j2 l2 _ h1 h2
    simp only [gap_zero]
    exact sub_le_sub
      (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
  | succ n ih =>
    intro j1 l1 j2 l2 hsum h1 h2
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    apply sub_le_sub
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j1 l1 h1)
      · have hs1 : c0 + (j1 : ℝ) + 1 = c0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j1 : ℝ) + 1 = a0 + ((j1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j1 + 1) l1 j2 l2 (by omega)
          (by push_cast; linarith) h2)
      · by_cases hstay : ((l1 + 1 : ℕ) : ℝ) * c0 ≤ (j1 : ℝ) * d0
        · have hf1 : d0 + (l1 : ℝ) + 1 = d0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l1 : ℝ) + 1 = b0 + ((l1 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j1 (l1 + 1) j2 l2 (by omega) hstay h2)
        · have hstay : (j1 : ℝ) * d0 < ((l1 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := failure_node k a0 b0 c0 d0 ha0 hb0 hc0 hd0 he hs hcond
            n j1 l1 j2 l2 (by omega) hstay h2
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))
    · apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
        (between_means_counts ha0 hb0 hc0 hd0 he hs j2 l2 h2)
      · have hs1 : c0 + (j2 : ℝ) + 1 = c0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        have hs2 : a0 + (j2 : ℝ) + 1 = a0 + ((j2 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hs1, hs2]
        exact max_le_max_right _ (ih (j2 + 1) l2 j1 l1 (by omega)
          (by push_cast; linarith) h1)
      · by_cases hstay : ((l2 + 1 : ℕ) : ℝ) * c0 ≤ (j2 : ℝ) * d0
        · have hf1 : d0 + (l2 : ℝ) + 1 = d0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          have hf2 : b0 + (l2 : ℝ) + 1 = b0 + ((l2 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hf1, hf2]
          exact max_le_max_right _ (ih j2 (l2 + 1) j1 l1 (by omega) hstay h1)
        · have hstay : (j2 : ℝ) * d0 < ((l2 : ℝ) + 1) * c0 := by
            have hlt := lt_of_not_ge hstay
            push_cast at hlt
            exact hlt
          have hz := failure_node k a0 b0 c0 d0 ha0 hb0 hc0 hd0 he hs hcond
            n j2 l2 j1 l1 (by omega) hstay h1
          rw [max_eq_right hz]
          exact le_max_right _ _
      · exact max_le_max_right _ (monotone_gap n _ _ _ _ _ _ (by positivity) (by positivity)
          (by positivity) (by positivity) (by linarith) (by linarith))

/-- Uniform equal-mean bound for every effective horizon satisfying
the single slack inequality, with no lower or upper cutoff on the mean. -/
theorem uniform_window (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b) = c/(c+d)) (hs : a+b < c+d)
    (hsl : ((k:ℝ) + (a+b) - (c+d) - 2)*d ≤ 2*(c+d)) :
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  have h := compare_window k a b c d ha hb hc hd he hs hsl
    (k+1) 0 0 0 0 (by omega) (by simp) (by simp)
  simp only [Nat.cast_zero, add_zero] at h
  rw [swap_gap (k+1) c d a b] at h
  linarith only [h]

end BerryWindow

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R1.H1 := by
  intro k a b c d ha hb hc hd he hs _ _ _ _ _ _ _ hsl
  exact BerryWindow.uniform_window k a b c d ha hb hc hd he hs hsl
