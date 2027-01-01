import OMAReductions.R_oeis_a215047_R1_H1_R1
import Mathlib

open OMA.S_oeis_a215047 Filter Topology MeasureTheory

private theorem flatBound (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, f n ≤ f (n+1)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, K ≤ f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨f N, eventually_atTop.2 ⟨N, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hN n hn)

private theorem belowSlope (f g w : ℕ → ℝ) (C a : ℝ) (ha : a < C)
    (hw : ∀ᶠ n in atTop, 0 < w n) (ht : Tendsto g atTop atTop)
    (hg : Tendsto (fun n => (g (n+1) - g n) * w n) atTop (𝓝 1))
    (hf : Tendsto (fun n => (f (n+1) - f n) * w n) atTop (𝓝 C)) :
    ∀ᶠ n in atTop, a < f n / g n := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have h := (hf.sub (hg.const_mul b)).eventually (Ioi_mem_nhds (show 0 < C - b * 1 by linarith))
  obtain ⟨K, hK⟩ := flatBound (fun n => f n - b * g n) (by
    filter_upwards [hw, h] with n hn hn'
    change 0 < (f (n+1) - f n) * w n - b * ((g (n+1) - g n) * w n) at hn'
    apply le_of_mul_le_mul_right _ hn
    linarith)
  have hh : Tendsto (fun n => b + K / g n) atTop (𝓝 b) := by
    simpa using (ht.const_div_atTop K).const_add b
  filter_upwards [hK, ht.eventually (eventually_gt_atTop 0),
    hh.eventually (Ioi_mem_nhds hab)] with n hk hn hl
  change K ≤ f n - b * g n at hk
  change 0 < g n at hn
  have h1 : b + K / g n ≤ f n / g n := by
    field_simp
    linarith
  exact lt_of_lt_of_le hl h1
theorem OMA.solution : OMA.R_oeis_a215047_R1_H1_R1.H2 := by
  intro f g w C hw0 hw hg hf
  obtain ⟨K, hK⟩ := flatBound (fun n => g n - n) (by
    filter_upwards [hw, hw0.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      hg.eventually (Ioi_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with n hn hw' hg'
    change w n < 1/2 at hw'
    change 1/2 < (g (n+1) - g n) * w n at hg'
    have hge : 1 ≤ g (n+1) - g n := by
      apply le_of_mul_le_mul_right _ hn
      linarith
    push_cast
    linarith)
  have ht : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop K tendsto_natCast_atTop_atTop)
    filter_upwards [hK] with n hn
    exact le_sub_iff_add_le.mp hn
  refine tendsto_order.mpr ⟨fun a ha => belowSlope f g w C a ha hw ht hg hf, ?_⟩
  intro b hb
  have hneg : Tendsto (fun n => ((-f (n+1)) - (-f n)) * w n) atTop (𝓝 (-C)) := by
    exact hf.neg.congr' (Eventually.of_forall fun n => by ring)
  have h := belowSlope (fun n => -f n) g w (-C) (-b) (by linarith) hw ht hg hneg
  simpa only [neg_div, neg_lt_neg_iff] using h
