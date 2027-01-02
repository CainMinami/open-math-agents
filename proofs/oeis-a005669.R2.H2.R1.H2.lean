import OMAReductions.R_oeis_a005669_R2_H2_R1

-- Step oeis-a005669.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a005669.R2.H2.R1
-- Credit: @CosmicCrusader23
-- Linear growth f j / (j + 1) -> 1 / 2 implies quadratic partial sum / N^2 -> 1 / 4.

open Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a005669_R2_H2_R1.H2 := by
  intro f hf
  let g : ℕ → ℝ := fun j => f j / ((j : ℝ) + 1) - 1 / 2
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := hf.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [sub_self] at h
    exact h
  have hfj (j : ℕ) : f j = (1 / 2 : ℝ) * ((j : ℝ) + 1) + g j * ((j : ℝ) + 1) := by
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    unfold g
    field_simp
    ring
  have hsum_lin (N : ℕ) :
      (∑ j ∈ range N, ((j : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_f (N : ℕ) :
      (∑ j ∈ range N, f j) =
        (N : ℝ) * ((N : ℝ) + 1) / 4 + ∑ j ∈ range N, g j * ((j : ℝ) + 1) := by
    calc
      ∑ j ∈ range N, f j
          = ∑ j ∈ range N, ((1 / 2 : ℝ) * ((j : ℝ) + 1) + g j * ((j : ℝ) + 1)) :=
        Finset.sum_congr rfl fun j _ => hfj j
      _ = (∑ j ∈ range N, (1 / 2 : ℝ) * ((j : ℝ) + 1)) +
            ∑ j ∈ range N, g j * ((j : ℝ) + 1) := Finset.sum_add_distrib
      _ = (1 / 2 : ℝ) * (∑ j ∈ range N, ((j : ℝ) + 1)) +
            ∑ j ∈ range N, g j * ((j : ℝ) + 1) := by rw [← Finset.mul_sum]
      _ = (N : ℝ) * ((N : ℝ) + 1) / 4 + ∑ j ∈ range N, g j * ((j : ℝ) + 1) := by
        rw [hsum_lin]
        ring
  have hterm1 :
      Tendsto (fun N : ℕ => ((N : ℝ) * ((N : ℝ) + 1) / 4) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
    have h1 : Tendsto (fun N : ℕ => (1 / 4 : ℝ) + (1 / 4 : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 4 + 0)) :=
      tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 / 4 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp
  have hterm2 :
      Tendsto (fun N : ℕ => (∑ j ∈ range N, g j * ((j : ℝ) + 1)) / (N : ℝ) ^ 2)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hg) (ε / 2) (by linarith) with ⟨M, hM⟩
    set C : ℝ := |∑ j ∈ range M, g j * ((j : ℝ) + 1)|
    have hC0 : 0 ≤ C := abs_nonneg _
    have htail : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    rcases (Metric.tendsto_atTop.mp htail) (ε / 2) (by linarith) with ⟨K, hK⟩
    refine ⟨max (max M K) 1, fun N hN => ?_⟩
    have hMN : M ≤ N := le_trans (le_trans (le_max_left M K) (le_max_left _ 1)) hN
    have hKN : K ≤ N := le_trans (le_trans (le_max_right M K) (le_max_left _ 1)) hN
    have h1N : 1 ≤ N := le_trans (le_max_right _ 1) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hsplit :
        (∑ j ∈ range N, g j * ((j : ℝ) + 1)) =
          (∑ j ∈ range M, g j * ((j : ℝ) + 1)) + ∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1) :=
      (Finset.sum_range_add_sum_Ico _ hMN).symm
    have hIco : |∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1)| ≤ (ε / 2) * (N : ℝ) ^ 2 := by
      calc
        |∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1)|
            ≤ ∑ j ∈ Finset.Ico M N, |g j * ((j : ℝ) + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Ico M N, (ε / 2) * ((j : ℝ) + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjM : M ≤ j := (Finset.mem_Ico.mp hj).1
            have hgj : |g j| < ε / 2 := by
              have := hM j hjM
              simpa [Real.dist_eq] using this
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
            exact mul_le_mul_of_nonneg_right hgj.le (by positivity)
        _ ≤ ∑ j ∈ range N, (ε / 2) * ((j : ℝ) + 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
            intro j hj
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        _ = (ε / 2) * (∑ j ∈ range N, ((j : ℝ) + 1)) := by rw [← Finset.mul_sum]
        _ = (ε / 2) * ((N : ℝ) * ((N : ℝ) + 1) / 2) := by rw [hsum_lin]
        _ ≤ (ε / 2) * (N : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have h1r : (1 : ℝ) ≤ N := by exact_mod_cast h1N
            nlinarith
    have hCsmall : C / (N : ℝ) ^ 2 < ε / 2 := by
      have h1 := hK N hKN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC0 hN2pos.le)] at h1
      exact h1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN2pos, hsplit]
    calc
      |(∑ j ∈ range M, g j * ((j : ℝ) + 1)) + ∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1)| /
          (N : ℝ) ^ 2
          ≤ (C + |∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1)|) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) hN2pos.le
      _ = C / (N : ℝ) ^ 2 + |∑ j ∈ Finset.Ico M N, g j * ((j : ℝ) + 1)| / (N : ℝ) ^ 2 :=
        add_div _ _ _
      _ ≤ C / (N : ℝ) ^ 2 + ((ε / 2) * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
        linarith [div_le_div_of_nonneg_right hIco hN2pos.le]
      _ = C / (N : ℝ) ^ 2 + ε / 2 := by rw [mul_div_cancel_right₀ _ hN2pos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hmain : Tendsto (fun N : ℕ => (∑ j ∈ range N, f j) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 4)) := by
    have hcomb := hterm1.add hterm2
    rw [add_zero] at hcomb
    refine hcomb.congr fun N => ?_
    rw [hsum_f, add_div]
  have hsq : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk => le_trans hk (Nat.le_self_pow (by decide : 2 ≠ 0) k)⟩
  refine (hmain.comp hsq).congr fun k => ?_
  simp [Nat.cast_pow]
