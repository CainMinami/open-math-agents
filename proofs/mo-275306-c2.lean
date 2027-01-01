import OMAStatements.S_mo_275306_c2
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

open OMA.S_mo_275306_c2

private lemma shiftPow (n : ℕ) (hn : 0 < n) (p : ℝ) :
    ((↑(n+1) : ℝ) ^ p) = (n : ℝ) ^ p * (1 + (n : ℝ)⁻¹) ^ p := by
  have hx : 0 < (n : ℝ) := by positivity
  rw [← Real.mul_rpow hx.le (by positivity)]
  push_cast
  rw [mul_add, mul_one, mul_inv_cancel₀ hx.ne']

private lemma diffPow (p : ℝ) :
    Tendsto (fun n : ℕ => (((↑(n+1) : ℝ) ^ p) - (n : ℝ) ^ p) /
      (n : ℝ) ^ (p - 1)) atTop (𝓝 p) := by
  have hd := (Real.hasDerivAt_rpow_const (x := 1) (p := p)
    (Or.inl one_ne_zero)).tendsto_slope_zero_right.comp
      (tendsto_inv_atTop_nhdsGT_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [Function.comp_def, smul_eq_mul, Real.one_rpow, mul_one, inv_inv] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : 0 < (n : ℝ) := by positivity
  rw [shiftPow n hn, Real.rpow_sub hx, Real.rpow_one]
  field_simp

private lemma lowerBound (f : ℕ → ℝ) (p L : ℝ) (hp : 0 < p)
    (hf : Tendsto (fun n : ℕ => (f (n+1) - f n) / (n : ℝ) ^ (p-1)) atTop (𝓝 L))
    (a : ℝ) (ha : a < L / p) :
    ∀ᶠ n : ℕ in atTop, a < f n / (n : ℝ) ^ p := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have h := ((diffPow p).const_mul b).eventually_lt hf ((lt_div_iff₀ hp).mp hb)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  let g (n : ℕ) := f n - b * (n : ℝ) ^ p
  have hmono (n : ℕ) (hn : N ≤ n) : g N ≤ g n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      obtain ⟨hs, hn0⟩ := hN n hn
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at hs
      apply ih.trans
      unfold g
      linarith
  have hz : Tendsto (fun n : ℕ => g N / (n : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop N, hz.eventually_const_lt (sub_neg.mpr hab)] with n hn hlt
  have hn0 := (hN n hn).2
  rw [lt_div_iff₀ (by positivity)] at hlt ⊢
  have hm := hmono n hn
  unfold g at hm hlt
  linarith

private lemma integrateDiff (f : ℕ → ℝ) (p L : ℝ) (hp : 0 < p)
    (hf : Tendsto (fun n : ℕ => (f (n+1) - f n) / (n : ℝ) ^ (p-1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ p) atTop (𝓝 (L / p)) := by
  refine tendsto_order.2 ⟨lowerBound f p L hp hf, ?_⟩
  intro a ha
  have hneg := lowerBound (fun n => -f n) p (-L) hp
    (by simpa only [neg_sub_neg, ← neg_div, neg_sub] using hf.neg) (-a)
    (by rw [neg_div]; exact neg_lt_neg ha)
  simpa only [neg_div, neg_lt_neg_iff] using hneg

private lemma varianceDiff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ρ : ℕ → ℝ) (v : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hv : 0 < v) (hvar : ∀ i, Var[X i; μ] = v)
    (hc : ∀ i k, cov[X i, X (i+k); μ] / v = ρ k) (n : ℕ) :
    partialVariance μ X (n+1) - partialVariance μ X n =
      2 * (∑ j ∈ range n, ρ (j+1) * v) + v := by
  have hsum : (∑ i ∈ range n, cov[X i, X n; μ]) = ∑ j ∈ range n, ρ (j+1) * v := by
    rw [← sum_range_reflect (fun j => ρ (j+1) * v) n]
    refine sum_congr rfl fun i hi => ?_
    have hin := mem_range.mp hi
    have h := (div_eq_iff hv.ne').mp (hc i (n-1-i+1))
    rw [show i + (n-1-i+1) = n by omega] at h
    exact h
  unfold partialVariance
  rw [sum_range_succ, variance_add (memLp_finsetSum' (range n) (fun i _ => hX i)) (hX n),
    covariance_sum_left' (fun i _ => hX i) (hX n), hsum, hvar]
  ring

private lemma shiftedLimit (ρ : ℕ → ℝ) (p C : ℝ)
    (h : Tendsto (fun k : ℕ => ρ k / (k : ℝ) ^ p) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => ρ (n+1) / (n : ℝ) ^ p) atTop (𝓝 C) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht := (h.comp (tendsto_add_atTop_nat 1)).mul
    ((hi.const_add 1).rpow_const (p := p) (Or.inl (by norm_num)))
  simp only [Function.comp_def, add_zero, Real.one_rpow, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [shiftPow n hn]
  field_simp

private lemma logLimit (f : ℕ → ℝ) (p K : ℝ) (hK : 0 < K)
    (h : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ p) atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => Real.log (f n) / (2 * Real.log n)) atTop (𝓝 (p / 2)) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (((h.log hK.ne').div_atTop hl).add_const p).div_const 2
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [h.eventually_const_lt hK, hl.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hf hlog hn
  have hx : 0 < (n : ℝ) := by positivity
  have hf' : f n ≠ 0 := by
    intro he
    rw [he, zero_div] at hf
    exact lt_irrefl _ hf
  rw [Real.log_div hf' (by positivity), Real.log_rpow hx]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_275306_c2.main := by
  intro Ω inst μ prob X ρ m v C α hX _hm hv hvar hc hC _ha ha hρ
  let V := partialVariance μ X
  let D (n : ℕ) := V (n+1) - V n
  have hD (n : ℕ) : D n = 2 * (∑ j ∈ range n, ρ (j+1) * v) + v :=
    varianceDiff μ X ρ v hX hv hvar hc n
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 2 - α := by linarith
  have hstep : Tendsto (fun n : ℕ => (D (n+1) - D n) / (n : ℝ) ^ (1-α-1))
      atTop (𝓝 (2 * v * C)) := by
    apply ((shiftedLimit ρ (-α) C hρ).const_mul (2*v)).congr'
    filter_upwards with n
    rw [hD, hD, sum_range_succ, show 1-α-1 = -α by ring]
    ring
  have hd := integrateDiff D (1-α) (2*v*C) h1 hstep
  have hvlim : Tendsto (fun n : ℕ => V n / (n : ℝ) ^ (2-α))
      atTop (𝓝 (2*v*C / ((1-α)*(2-α)))) := by
    rw [← div_div]
    apply integrateDiff V (2-α) _ h2
    rw [show 2-α-1 = 1-α by ring]
    exact hd
  refine ⟨hvlim, ?_⟩
  unfold HasHurstExponent
  rw [show 1 - α/2 = (2-α)/2 by ring]
  exact logLimit V (2-α) (2*v*C / ((1-α)*(2-α))) (by positivity) hvlim
