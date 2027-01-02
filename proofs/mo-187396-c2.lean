import OMAStatements.S_mo_187396_c2

section
open OMA.S_mo_187396_c2 Finset

private theorem stepS (n : ℕ) (x : ℝ) :
    geomPartialSum (n + 1) x = geomPartialSum n x + x ^ (n + 1) :=
  sum_range_succ _ _

private theorem geomId (n : ℕ) (x : ℝ) : (1 - x) * geomPartialSum n x = 1 - x ^ (n + 1) :=
  mul_neg_geom_sum x (n + 1)

private theorem posS (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < geomPartialSum n x :=
  geom_sum_pos hx n.succ_ne_zero

private theorem monoS {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    geomPartialSum n x < geomPartialSum n y :=
  sum_lt_sum (fun i _ => pow_le_pow_left₀ hx h.le i) ⟨1, mem_range.2 (by omega), by simpa⟩

private theorem chord {a : ℝ} (hb : 0 ≤ 1-a) (hab : 1-a ≤ a) (n : ℕ) :
    (n:ℝ)*(a^(n+1)-(1-a)^(n+1)) ≤ geomPartialSum n a - geomPartialSum n (1-a) := by
  induction n with
  | zero => simp [geomPartialSum]
  | succ n ih =>
    rw [stepS, stepS, Nat.cast_succ]
    linear_combination ih + ((n:ℝ)+1) * mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hab n)
      (mul_nonneg (hb.trans hab) hb)

private theorem rootExists (n : ℕ) (p : ℝ) (hp : 1/2 ≤ p) (hq : p ≤ ((n:ℝ)+1)/((n:ℝ)+2)) :
    ∃ t ∈ Set.Icc (1/2 : ℝ) 1, IsRoot n p t := by
  rw [le_div_iff₀ (by positivity)] at hq
  obtain ⟨t, ht, he⟩ : (0:ℝ) ∈
      (fun t => (1-p)*geomPartialSum n t - p*geomPartialSum n (1-t)) '' Set.Icc (1/2) 1 := by
    refine intermediate_value_Icc (by norm_num) (by unfold geomPartialSum; fun_prop) ⟨?_, ?_⟩
    · norm_num
      nlinarith [posS n (x := 2⁻¹) (by norm_num)]
    · simp [geomPartialSum, zero_geom_sum]
      linarith
  exact ⟨t, ht, sub_eq_zero.1 he⟩

private theorem fmono {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn
    (fun t => geomPartialSum n t / (geomPartialSum n t + geomPartialSum n (1-t))) (Set.Icc 0 1) := by
  intro x hx y hy h
  have hy' := sub_nonneg.2 hy.2
  have := mul_lt_mul'' (monoS hn hx.1 h) (monoS hn hy' (sub_lt_sub_left h 1))
    (posS n hx.1).le (posS n hy').le
  dsimp only
  rw [div_lt_div_iff₀ (add_pos (posS n hx.1) (posS n (sub_nonneg.2 hx.2)))
    (add_pos (posS n (hx.1.trans h.le)) (posS n hy'))]
  linarith

private theorem ratio {n : ℕ} {p t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : IsRoot n p t) :
    geomPartialSum n t / (geomPartialSum n t + geomPartialSum n (1-t)) = p := by
  rw [div_eq_iff (add_pos (posS n ht.1) (posS n (sub_nonneg.2 ht.2))).ne']
  unfold IsRoot at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_187396_c2.main := by
  have hhalf (n : ℕ) : IsRoot n (1/2) (1/2) := by
    unfold IsRoot
    norm_num
  have edge (n : ℕ) : IsRoot n (((n:ℝ)+1)/((n:ℝ)+2)) 1 := by
    simp [IsRoot, geomPartialSum, zero_geom_sum]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, fun n _ => ⟨hhalf n, edge n⟩, ?_, ?_⟩
  · intro n hn p hp hq
    obtain ⟨t, ht, hr⟩ := rootExists n p hp hq
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    exact ⟨t, ⟨ht'.1, ht.2, hr⟩, fun u ⟨hu, hu', hs⟩ => (fmono hn).injOn ⟨hu, hu'⟩ ht'
      ((ratio ⟨hu, hu'⟩ hs).trans (ratio ht' hr).symm)⟩
  · intro n hn p t hp hq ht ht' hr
    have hb : 0 ≤ 1-t := by linarith
    have hsum := add_pos (posS n ht) (posS n hb)
    have h : p * (geomPartialSum n t + geomPartialSum n (1-t)) = geomPartialSum n t := by
      unfold IsRoot at hr
      linarith
    have hmid : 1/2 ≤ t := le_of_not_gt fun c => by
      nlinarith [monoS hn ht (show t < 1-t by linarith), posS n ht]
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    refine ⟨le_of_mul_le_mul_right ?_ hsum, ?_, ?_⟩
    · linear_combination h + geomId n t - geomId n (1-t)
        + pow_le_pow_left₀ hb (show 1-t ≤ t by linarith) (n+1)
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hsum
      have hs : geomPartialSum n t + geomPartialSum n t ≤ ((n:ℝ)+1)*(1+t^n) := by
        have := sum_le_sum fun i (hi : i ∈ range (n+1)) => show t^i + t^(n+1-1-i) ≤ 1 + t^n by
          rw [Nat.add_sub_cancel, ← pow_mul_pow_sub t (mem_range_succ_iff.1 hi)]
          nlinarith [pow_le_one₀ ht ht' (n := i), pow_le_one₀ ht ht' (n := n-i)]
        rw [sum_add_distrib, sum_range_reflect (t ^ ·)] at this
        exact this.trans_eq (by simp [mul_add])
      have hg : ∑ i ∈ range 2, (1-t)^i ≤ geomPartialSum n (1-t) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn))
          fun _ _ _ => pow_nonneg hb _
      rw [geom_sum_two] at hg
      linear_combination hs + ((n:ℝ)+1) * geomId n t
        + ((n:ℝ)+1)*(1-t) * pow_le_of_le_one ht ht' (Nat.one_le_iff_ne_zero.1 hn)
        + ((n:ℝ)+1)*(1+t) * hg + 2*((n:ℝ)+2) * h
    · rw [le_div_iff₀ hn']
      refine le_of_mul_le_mul_right ?_ hsum
      linear_combination chord hb (show 1-t ≤ t by linarith) n
        + (n:ℝ) * geomId n (1-t) - n * geomId n t - ((n:ℝ)+2) * h
  · intro n hn p q t u hp hpq hq ht ht' hr hu hu' hs
    exact ((fmono hn).lt_iff_lt ⟨ht, ht'⟩ ⟨hu, hu'⟩).1
      ((ratio ⟨ht, ht'⟩ hr).trans_lt (hpq.trans_eq (ratio ⟨hu, hu'⟩ hs).symm))
  · intro p hp hq
    refine ⟨by linarith, by linarith, ?_⟩
    simp [IsRoot, geomPartialSum, sum_range_succ]
    ring
  · intro p hp hq
    obtain ⟨t, ht, hr⟩ := rootExists 2 p hp.le (by norm_num; exact hq)
    have he := hr
    simp [IsRoot, geomPartialSum, sum_range_succ] at he
    dsimp only
    rw [show -3+28*p-28*p^2 = (2*p+1-(4*p-2)*t)^2 by linear_combination (8*p-4)*he,
      Real.sqrt_sq (by nlinarith [ht.2]), sub_sub_cancel,
      mul_div_cancel_left₀ t (by linarith : 4*p-2 ≠ 0)]
    exact ⟨by linarith [ht.1], ht.2, hr⟩

end
