import OMAReductions.R_Erdos208_erdos_208_parts_ii_R2_H2_R1_H2_R1

-- Credit: @djinyus
-- Source: https://www.erdosproblems.com/208 (part ii)
-- For fixed j the factor 1/log h in Chebyshev's bound absorbs both
-- discarded ranges. The threshold is chosen after j.
open Filter Topology Real

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_ii_R2_H2_R1_H2_R1.H1 := by
  intro j
  let c : ℝ := (1 + 1 / ((j : ℝ) + 1)) * (Real.pi ^ 2 / 6)
  let d : ℝ := 1 / (4 * ((j : ℝ) + 1))
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have grow : Tendsto (fun y : ℝ => y / log y) atTop atTop := by
    have little : Tendsto (fun y : ℝ => log y / y) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      · filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
        exact div_pos (log_pos hy) (by linarith)
    simpa only [Pi.inv_def, inv_div] using little.inv_tendsto_nhdsGT_zero
  let t (x : ℕ) := log x / log (log x)
  have ht : Tendsto t atTop atTop := grow.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let h (x : ℕ) := ⌊c * t x⌋₊
  have hh : Tendsto (fun x => (h x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (ht.const_mul_atTop hc))
  have lim : ∀ᶠ x in atTop, 2 * (Nat.primeCounting (h x) : ℝ) ≤ d * t x := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hh.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
      hh.eventually (eventually_gt_atTop 1),
      (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop (2 * (log 4 + 1) * c / d))]
      with x tx bound hx diff
    rw [Nat.floor_natCast] at bound
    have hl := log_pos hx
    have hp : 0 < log 4 + 1 := by have := log_pos (show (1:ℝ) < 4 by norm_num); linarith
    have hu : (h x : ℝ) ≤ c * t x := Nat.floor_le (by positivity)
    have cap : 2 * (log 4 + 1) * c ≤ log (h x) * d := (div_le_iff₀ hd).mp diff
    refine (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hl]
    calc
      _ ≤ 2 * ((log 4 + 1) * (c * t x)) := by gcongr
      _ = 2 * (log 4 + 1) * c * t x := by ring
      _ ≤ log (h x) * d * t x := by gcongr
      _ = _ := by ring
  obtain ⟨X,hX⟩ := eventually_atTop.1 lim
  refine ⟨X, fun x hx => ?_⟩
  simpa only [h,c,d,t,mul_div_assoc] using hX x hx
