import OMAReductions.R_oeis_a080735_R1

open OMA.S_oeis_a080735

private lemma a_pos (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : ∀ m : ℕ, 1 ≤ a x y (m + 1)
  | 0 => by simp [a]
  | m + 1 => by
    have ih := a_pos x y hx hy m
    simp only [a]
    split_ifs
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · omega

private lemma bounded_of_tendsto (f : ℕ → ℝ) (h : ∃ C : ℝ, Filter.Tendsto f Filter.atTop (nhds C)) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |f n| ≤ B := by
  rcases h with ⟨C, ht⟩
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 (by norm_num)
  let M : ℝ := ((Finset.range (N + 1)).image (fun k => |f k|)).sup'
    ⟨|f 0|, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩ id
  refine ⟨max M (|C| + 1), fun n _ => ?_⟩
  by_cases hlt : n < N + 1
  · refine le_trans ?_ (le_max_left M (|C| + 1))
    exact Finset.le_sup' (f := id) (Finset.mem_image_of_mem (fun k => |f k|) (Finset.mem_range.mpr hlt))
  · refine le_trans ?_ (le_max_right M (|C| + 1))
    have hd : |f n - C| < 1 := by simpa [Real.dist_eq] using hN n (by omega)
    have htri : |f n| ≤ |f n - C| + |C| := by
      simpa using abs_add_le (f n - C) C
    linarith

theorem OMA.solution : OMA.R_oeis_a080735_R1.H1 := by
  refine ⟨fun x y n hx hy hn1 => ?_, fun x y => ⟨rfl, ?_⟩, bounded_of_tendsto⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    exact a_pos x y hx hy m
  · norm_num [a]
