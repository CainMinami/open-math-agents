import OMAStatements.S_mo_368509_c2

open OMA.S_mo_368509_c2 Filter Topology

private theorem closed_region (n : ℕ) : IsClosed (region n) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (Real.continuous_mul_log.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.mul continuous_fst)))

private theorem convex_region (n : ℕ) : Convex ℝ (region n) := by
  rintro p ⟨hp, hl, hu⟩ q ⟨hq, hl', hu'⟩ a b ha hb hab
  have h := Real.convexOn_mul_log.2
    (show p.1 ∈ Set.Ici (0 : ℝ) from le_trans zero_le_one hp)
    (show q.1 ∈ Set.Ici (0 : ℝ) from le_trans zero_le_one hq) ha hb hab
  simp only [region, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at *
  refine ⟨?_, h.trans (add_le_add (mul_le_mul_of_nonneg_left hl ha)
    (mul_le_mul_of_nonneg_left hl' hb)), ?_⟩
  · nlinarith
  · exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hu' hb)).trans (by apply le_of_eq; ring)

private theorem bounds (n : ℕ) :
    region n ⊆ Set.Icc (0, 0) (Real.exp n, (n : ℝ) * Real.exp n) := by
  rintro p ⟨hx, hl, hu⟩
  have hx0 : 0 < p.1 := lt_of_lt_of_le zero_lt_one hx
  have he := (Real.log_le_iff_le_exp hx0).mp
    (le_of_mul_le_mul_left (hl.trans (hu.trans_eq (mul_comm _ _))) hx0)
  exact ⟨⟨hx0.le, (mul_nonneg hx0.le (Real.log_nonneg hx)).trans hl⟩,
    ⟨he, hu.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩⟩

private theorem finite_points (n : ℕ) : (points n).Finite := by
  refine (Set.finite_Icc (0, 0) (⌈Real.exp n⌉, ⌈(n : ℝ) * Real.exp n⌉)).subset ?_
  intro z hz
  obtain ⟨⟨h, h'⟩, hx, hy⟩ := bounds n hz
  change (0 : ℝ) ≤ (z.1 : ℝ) at h
  change (0 : ℝ) ≤ (z.2 : ℝ) at h'
  change (z.1 : ℝ) ≤ Real.exp n at hx
  change (z.2 : ℝ) ≤ (n : ℝ) * Real.exp n at hy
  exact ⟨⟨by exact_mod_cast h, by exact_mod_cast h'⟩,
    ⟨by exact_mod_cast hx.trans (Int.le_ceil _), by exact_mod_cast hy.trans (Int.le_ceil _)⟩⟩

private theorem count_lower (n : ℕ) : 2 ^ n ≤ (points n).ncard := by
  let f : Fin (2 ^ n) → ℤ × ℤ := fun i => (i.val + 1, n * ((i.val : ℤ) + 1))
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg Prod.fst h
    simp [f] at e
    exact Fin.ext e
  have sub : Set.range f ⊆ points n := by
    rintro _ ⟨i, rfl⟩
    have hx : (i.val : ℝ) + 1 ≤ (2 : ℝ)^n := by exact_mod_cast i.isLt
    have hlog := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hlog
    have ht : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hn : Real.log ((i.val : ℝ) + 1) ≤ n :=
      hlog.trans (by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n))
    simp only [points, region, Set.mem_ofPred_eq, f, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Int.cast_mul]
    exact ⟨by simp, (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (mul_comm _ _), le_rfl⟩
  simpa [Set.ncard_range_of_injective inj] using Set.ncard_le_ncard sub (finite_points n)

theorem OMA.solution : type_of% @OMA.S_mo_368509_c2.main := by
  refine ⟨fun n => ⟨closed_region n, convex_region n,
    isCompact_Icc.isBounded.subset (bounds n), finite_points n, count_lower n⟩, ?_⟩
  rintro ⟨C, k, h⟩
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1 : ℝ) < 2 by norm_num)).const_mul ((C : ℝ) * 2 ^ k)
  rw [mul_zero] at lim
  obtain ⟨b, hb, hbig⟩ := ((eventually_ge_atTop 2).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hbig
  have hnat : C * 2 ^ k * b ^ k < 2 ^ b := by exact_mod_cast hbig
  have hsmall := h (2 ^ b)
  rw [Nat.size_eq_bits_len (2 ^ b), Nat.size_pow] at hsmall
  have hle : C * (b + 1 + 1) ^ k ≤ C * 2 ^ k * b ^ k := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact (Nat.lt_size.mpr (count_lower (2 ^ b))).not_ge
    (hsmall.trans (hle.trans hnat.le))
