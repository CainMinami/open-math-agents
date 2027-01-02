import OMAStatements.S_mo_484024_c2

open Filter Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_484024_c2.main := by
  intro α ha
  have hlim := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).bound
    (show 0 < min (α / 4) 1 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,
    eventually_ge_atTop 2] with n hn hn2
  intro A hA hd
  let t := (n : ℝ) ^ (3/4 : ℝ)
  let u := (n : ℝ) ^ (1/4 : ℝ)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn1
  have hu : 0 < u := by unfold u; positivity
  have ht : 0 < t := by unfold t; positivity
  change ‖Real.log (n : ℝ)‖ ≤ min (α / 4) 1 * ‖u‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hu] at hn
  have herr : t * log n ≤ α * n / 4 := by
    have heq : t * u = n := by
      unfold t u
      rw [← Real.rpow_add hn0]
      norm_num
    calc
      _ ≤ t * (α / 4 * u) := by gcongr; exact hn.trans (by gcongr; exact min_le_left _ _)
      _ = α / 4 * (t * u) := by ring
      _ = _ := by rw [heq]; ring
  intro W m
  have hw : W ≤ ⌊t⌋₊ := by
    apply Nat.floor_mono
    have hut : u ≤ t := Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num)
    have hmin := mul_le_mul_of_nonneg_right (min_le_right (α / 4) 1) hu.le
    linarith [Real.log_le_sub_one_of_pos hl]
  let B := A.filter (fun p => ¬ p ≤ ⌊t⌋₊)
  have hsmall : (↑(A.filter (fun p => p ≤ ⌊t⌋₊)).card : ℝ) ≤ t := by
    refine le_trans ?_ (Nat.floor_le ht.le)
    norm_cast
    have hs : A.filter (fun p => p ≤ ⌊t⌋₊) ⊆ Icc 1 ⌊t⌋₊ := by
      intro p hp
      obtain ⟨hp, hle⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hA p hp).1.pos, hle⟩
    simpa [Nat.card_Icc] using card_le_card hs
  have hcount : (A.card : ℝ) ≤ t + B.card := by
    have hc : (A.filter (fun p => p ≤ ⌊t⌋₊)).card + B.card = A.card :=
      card_filter_add_card_filter_not _
    rw [← hc, Nat.cast_add]
    exact add_le_add_left hsmall _
  have hm : 0 < m := by
    apply Finset.prod_pos
    intro q hq
    exact (mem_filter.mp hq).2.pos
  let R := (range m).filter (fun b => Nat.Coprime b m)
  have maps : ∀ p ∈ B, p % m ∈ R := by
    intro p hp
    obtain ⟨hp, hbig⟩ := mem_filter.mp hp
    have pp := (hA p hp).1
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hm), ?_⟩
    change Nat.gcd (p % m) m = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    apply pp.coprime_iff_not_dvd.mpr
    intro hdvd
    obtain ⟨q, hq, hdq⟩ := (pp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hdvd
    obtain ⟨hr, pq⟩ := mem_filter.mp hq
    exact hbig ((Nat.le_of_dvd pq.pos hdq).trans ((Nat.le_of_lt_succ (mem_range.mp hr)).trans hw))
  calc
    _ < (B.card : ℝ) * (3/4 * log n) := by
      linarith [(div_lt_iff₀ hl).mp hd, mul_le_mul_of_nonneg_right hcount hl.le,
        mul_pos ha hn0]
    _ = ∑ _p ∈ B, 3/4 * log n := by simp
    _ ≤ ∑ p ∈ B, log p := by
      apply sum_le_sum
      intro p hp
      have hpt : t < (p : ℝ) := Nat.lt_of_floor_lt (lt_of_not_ge (mem_filter.mp hp).2)
      simpa [t, Real.log_rpow hn0] using (Real.log_le_log ht hpt.le)
    _ = ∑ b ∈ R, ∑ p ∈ B.filter (fun p => p % m = b), log p :=
      (sum_fiberwise_of_maps_to (g := fun p => p % m) maps (fun p => log p)).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (filter_subset _ _)
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (hA p (mem_filter.mp hp).1).1.pos)
