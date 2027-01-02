import OMAStatements.S_mo_369735_c2

open OMA.S_mo_369735_c2 Filter

private lemma bracket (n k : ℕ) (hk : k ≠ 0) :
    ∃ a : ℕ, a ^ k ≤ n ∧ n < (a + 1) ^ k := by
  have h : ∃ a : ℕ, n < (a + 1) ^ k :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hk _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  generalize he : Nat.find h = a
  cases a with
  | zero => simp [zero_pow hk]
  | succ b => exact le_of_not_gt (Nat.find_min h (m := b) (by omega))

private lemma posSlope {k : ℕ} (hk : 2 ≤ k) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    0 < powerSlope k u v := by
  unfold powerSlope
  apply Finset.sum_pos' (fun i _ => by positivity)
  refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact pow_pos hu _

private lemma factor (k : ℕ) (a u v : ℝ) :
    powerSlope k (a + u) (a + v) * (u - v) = (a + u) ^ k - (a + v) ^ k := by
  simpa only [powerSlope, add_sub_add_left_eq_sub] using geom_sum₂_mul (a + u) (a + v) k

theorem OMA.solution : type_of% @OMA.S_mo_369735_c2.main := by
  intro n k hk
  obtain ⟨a, ha, hb⟩ := bracket n k (by omega)
  refine ⟨a, ha, hb, ?_⟩
  let r := n - a ^ k
  let x := fraction k a r
  let D := fun t : ℝ => powerSlope k ((a : ℝ) + 1) (a + t)
  have hr : (r : ℝ) = n - (a : ℝ) ^ k := by
    simp [r, Nat.cast_sub ha]
  have hu : (n : ℝ) < ((a : ℝ) + 1) ^ k := by exact_mod_cast hb
  have step (i : ℕ) :
      x (i+1) = x i + ((n : ℝ) - (a + x i) ^ k) / D (x i) := by
    change refine k a r (x i) = _
    unfold refine
    rw [hr, sub_sub_sub_cancel_right]
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < D t :=
    posSlope hk (by positivity) (by positivity)
  have advance (i : ℕ) (hi : 0 ≤ x i) :
      D (x i) * (x (i+1) - x i) = (n : ℝ) - (a + x i) ^ k := by
    rw [step, add_sub_cancel_left, mul_div_cancel₀ _ (pos _ hi).ne']
  have inv (i : ℕ) : 0 ≤ x i ∧ (a + x i) ^ k ≤ (n : ℝ) ∧ x i ≤ x (i+1) := by
    have grow (j : ℕ) (hj : 0 ≤ x j) (hp : (a + x j) ^ k ≤ (n : ℝ)) :
        x j ≤ x (j+1) := by
      rw [step]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp) (pos _ hj).le)
    induction i with
    | zero =>
      have h0 : (a + x 0) ^ k ≤ (n : ℝ) := by
        change ((a : ℝ) + 0) ^ k ≤ _
        rw [add_zero]
        exact_mod_cast ha
      exact ⟨le_rfl, h0, grow _ le_rfl h0⟩
    | succ i ih =>
      obtain ⟨hi, _, hg⟩ := ih
      have hj := hi.trans hg
      have h1 : x (i+1) ≤ 1 := by
        apply le_of_sub_nonneg
        apply nonneg_of_mul_nonneg_right _ (pos _ hi)
        have hf : D (x i) * (1 - x i) = _ := factor k a 1 (x i)
        rw [show 1 - x (i+1) = (1 - x i) - (x (i+1) - x i) by ring,
          mul_sub, hf, advance i hi]
        linarith
      have hd : powerSlope k (a + x (i+1)) (a + x i) ≤ D (x i) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (add_le_add_right h1 _) _) (by positivity)
      have hp : (a + x (i+1)) ^ k ≤ (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hg)
        rw [factor, advance i hi] at h
        linarith only [h]
      exact ⟨hj, hp, grow _ hj hp⟩
  have hm : Monotone x := monotone_nat_of_le_succ (fun i => (inv i).2.2)
  have hbdd : BddAbove (Set.range x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have h := le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
      ((inv i).2.1.trans hu.le)
    exact le_of_add_le_add_left h
  let y := ⨆ i, x i
  have hy : Tendsto x atTop (nhds y) := tendsto_atTop_ciSup hm hbdd
  have hy0 : 0 ≤ y := le_of_tendsto_of_tendsto tendsto_const_nhds hy
    (Eventually.of_forall fun i => (inv i).1)
  have hs : Tendsto (fun i => x (i+1)) atTop (nhds y) :=
    hy.comp (tendsto_add_atTop_nat 1)
  have hc : Continuous D := by
    unfold D powerSlope
    fun_prop
  have hlim := ((hc.tendsto y).comp hy).mul (hs.sub hy)
  have ht : Tendsto (fun i => (n : ℝ) - (a + x i) ^ k) atTop (nhds 0) := by
    rw [sub_self, mul_zero] at hlim
    exact hlim.congr (fun i => advance i (inv i).1)
  have he : ((a : ℝ) + y) ^ k = n := by
    have h' : Tendsto (fun i => (n : ℝ) - (a + x i) ^ k) atTop
        (nhds ((n : ℝ) - (a + y) ^ k)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.add hy).pow k)
    exact (sub_eq_zero.mp (tendsto_nhds_unique h' ht)).symm
  have hy1 : y < 1 := by
    by_contra! h
    exact hu.not_ge ((pow_le_pow_left₀ (by positivity) (add_le_add_right h (a : ℝ)) k).trans he.le)
  refine ⟨?_, hm, y, hy0, hy1, he, hy⟩
  have hf := factor k a 1 0
  simp only [sub_zero, mul_one, add_zero] at hf
  change refine k a r 0 = _
  simp [refine, hf, r]
