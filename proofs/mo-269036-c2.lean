import OMAStatements.S_mo_269036_c2

open Filter Topology OMA.S_mo_269036_c2

theorem OMA.solution : type_of% @OMA.S_mo_269036_c2.main := by
  intro P hp ht hr
  let B := fun f : ℕ → ℝ => ∀ i, f i ∈ Set.Icc (0 : ℝ) 1
  have dom {f} (hf : B f) (i j : ℕ) : P i j * f j ≤ P i j :=
    mul_le_of_le_one_right (hp i j) (hf j).2
  have sm {f} (hf : B f) (i : ℕ) : Summable (fun j => P i j * f j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hp i j) (hf j).1)
      (dom hf i) (hr i).1
  have bd (n : ℕ) : B (survive P n) := by
    induction n with
    | zero => exact fun _ => ⟨zero_le_one, le_rfl⟩
    | succ n ih =>
      intro i
      rw [survive, step]
      exact ⟨tsum_nonneg (fun j => mul_nonneg (hp i j) (ih j).1),
        ((sm ih i).tsum_le_tsum (dom ih i) (hr i).1).trans (hr i).2⟩
  have anti : Antitone (survive P) := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero => exact fun i => (bd 1 i).2
    | succ n ih =>
      intro i
      exact (sm (bd (n+1)) i).tsum_le_tsum
        (fun j => mul_le_mul_of_nonneg_left (ih j) (hp i j)) (sm (bd n) i)
  let h := fun i => ⨅ n, survive P n i
  have low (i : ℕ) : BddBelow (Set.range (fun n => survive P n i)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (bd n i).1⟩
  have lim (i : ℕ) : Tendsto (fun n => survive P n i) atTop (𝓝 (h i)) :=
    tendsto_atTop_ciInf (fun _ _ e => anti e i) (low i)
  have bh : B h := fun i =>
    isClosed_Icc.mem_of_tendsto (lim i) (Eventually.of_forall fun n => bd n i)
  have fix : step P h = h := by
    funext i
    have t : Tendsto (fun n => step P (survive P n) i) atTop (𝓝 (step P h i)) := by
      unfold step
      apply tendsto_tsum_of_dominated_convergence (hr i).1
      · exact fun j => (lim j).const_mul _
      · exact Eventually.of_forall fun n j => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp i j) (bd n j).1)]
          exact dom (bd n) i j
    apply tendsto_nhds_unique t
    simpa only [survive] using (tendsto_add_atTop_iff_nat 1).2 (lim i)
  have bound (f : ℕ → ℝ) (bf : B f) (sub : f ≤ step P f)
      (k : ℕ) (c : ℝ) (tail : ∀ j ≥ k, f j ≤ c) (i : ℕ) : f i ≤ c * h i := by
    have aux (n : ℕ) : ∀ a, k ≤ a + n → f a ≤ c * survive P n a := by
      induction n with
      | zero =>
        intro a ha
        simpa [survive] using tail a ha
      | succ n ih =>
        intro a ha
        apply (sub a).trans
        rw [survive, step, step, ← tsum_mul_left]
        apply (sm bf a).tsum_le_tsum _ ((sm (bd n) a).mul_left c)
        intro j
        by_cases e : j ≤ a
        · simp [ht a j e]
        · rw [mul_left_comm c]
          exact mul_le_mul_of_nonneg_left (ih j (by omega)) (hp a j)
    apply ge_of_tendsto ((lim i).const_mul c)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact aux n i (by omega)
  refine ⟨h, lim, bh, fix, ?_, ?_⟩
  · intro f bf sub i
    simpa using bound f bf sub 0 1 (fun j _ => (bf j).2) i
  rintro ⟨i, hi⟩
  have tail (k : ℕ) (c : ℝ) (hc : c < 1) : ∃ j ≥ k, c < h j := by
    by_contra! e
    exact (mul_lt_of_lt_one_left hi hc).not_ge (bound h bh (le_of_eq fix.symm) k c e i)
  have norm (n : ℕ) : (⨆ j, survive P n j) = 1 := by
    refine le_antisymm (ciSup_le fun j => (bd n j).2) (le_of_not_gt fun e => ?_)
    obtain ⟨j, _, hj⟩ := tail 0 _ e
    have ub : BddAbove (Set.range (survive P n)) :=
      ⟨1, by rintro _ ⟨a, rfl⟩; exact (bd n a).2⟩
    exact hj.not_ge ((ciInf_le (low j) n).trans (le_ciSup ub j))
  exact ⟨tail, norm, by simp only [norm, Real.one_rpow]; exact tendsto_const_nhds⟩
