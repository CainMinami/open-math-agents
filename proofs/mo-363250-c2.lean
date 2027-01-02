import OMAStatements.S_mo_363250_c2

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_363250_c2.main := by
  intro E _ _ _ _ _ μ _ L _ F S a R fund _ symmS ha hR sub shell gap small big
  have bound : ∀ C ⊆ S, (∀ x ∈ C, -x ∈ C) → Convex ℝ C →
      μ C < μ F * 2 ^ Module.finrank ℝ E := by
    intro C hC hs hc
    apply lt_of_le_of_lt (measure_mono ?_) small
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra! h
    have hp : 0 < ‖x‖ := by linarith
    have hz : (0 : E) ∈ C := by
      have hm := hc hx (hs x hx) (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
      simpa using hm
    let t := a / 2 / ‖x‖
    have ht : 0 ≤ t := by unfold t; positivity
    have hu : t ≤ 1 := (div_le_one hp).2 h.le
    have hm : t • x ∈ C := by
      simpa using hc hx hz ht (sub_nonneg.mpr hu) (add_sub_cancel ..)
    apply gap _ (hC hm)
    rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hp.ne']
  refine ⟨?_, bound, fun hc => (bound S (Set.Subset.refl _) symmS hc).asymm big⟩
  obtain ⟨x, hx, hxR⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    fund (fun y hy => by simpa [mem_closedBall] using hy)
    (convex_closedBall (0 : E) R) (big.trans_le (measure_mono sub))
  rw [mem_closedBall, dist_zero_right] at hxR
  have hp : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (fun e => hx (Subtype.ext e))
  let n := ⌈a / ‖(x : E)‖⌉₊
  have hn : a ≤ (n : ℝ) * ‖(x : E)‖ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have upper : (n : ℝ) * ‖(x : E)‖ ≤ R := by
    by_cases h : a ≤ ‖(x : E)‖
    · have h1 : n ≤ 1 := Nat.ceil_le.mpr (by simpa using (div_le_one hp).mpr h)
      have h2 : (n : ℝ) ≤ 1 := by exact_mod_cast h1
      nlinarith
    · have h1 : (n : ℝ) < a / ‖(x : E)‖ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 := (lt_div_iff₀ hp).mp (show (n : ℝ) - 1 < a / ‖(x : E)‖ by linarith)
      linarith
  have eq : ‖((n • x : L) : E)‖ = (n : ℝ) * ‖(x : E)‖ := by
    change ‖n • (x : E)‖ = _
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [← eq] at hn upper
  refine ⟨n • x, ?_, shell _ hn upper, hn⟩
  intro e
  rw [e] at hn
  simp at hn
  exact ha.not_ge hn
