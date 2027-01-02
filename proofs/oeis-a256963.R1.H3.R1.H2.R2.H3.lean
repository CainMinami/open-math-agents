import OMAReductions.R_oeis_a256963_R1_H3_R1_H2_R2

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a256963_R1_H3_R1_H2_R2.H3 := by
  classical
  intro s sign d u mem bad rare pair
  let B : ℕ → Fin d → Bool := fun i a => decide (s (i+1+a.val) = 1)
  let F : (Fin d → Bool) → ℝ := fun b =>
    if h : ∃ j, B j = b then u h.choose else 0
  have rep (i : ℕ) : F (B i) = u i := by
    have h : ∃ j, B j = B i := ⟨i,rfl⟩
    dsimp only [F]
    rw [dif_pos h]
    apply mem
    intro a ha
    have eq := congrFun h.choose_spec ⟨a,ha⟩
    change decide (s (h.choose+1+a) = 1) = decide (s (i+1+a) = 1) at eq
    rcases sign (h.choose+1+a) with ht|ht <;> rcases sign (i+1+a) with hi|hi <;>
      simp [ht, hi] at eq ⊢ <;> norm_num at eq
  let M := ∑ b, |F b|
  have nonneg : 0 ≤ M := sum_nonneg (fun _ _ => abs_nonneg _)
  let v := fun i => s i * u i
  have bound (i : ℕ) : |v i| ≤ M := by
    have hb : |F (B i)| ≤ M := single_le_sum (f := fun b => |F b|)
      (fun _ _ => abs_nonneg _) (mem_univ (B i))
    rw [rep] at hb
    rcases sign i with h | h <;> simpa [v, h] using hb
  have control (n : ℕ) : |∑ i ∈ range n, v i| ≤ (bad n).card * M := by
    obtain ⟨σ,hσ,good⟩ := pair n
    have perm : (∑ i ∈ range n, v (σ i)) = ∑ i ∈ range n, v i :=
      Finset.sum_nbij σ (fun _ hi => hσ.mapsTo hi) hσ.injOn hσ.surjOn (fun _ _ => rfl)
    have sumB : |∑ i ∈ range n, (v i + v (σ i))| ≤ (bad n).card * (M+M) := by
      calc
        _ ≤ ∑ i ∈ range n, |v i + v (σ i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range n, if i ∈ bad n then M+M else 0 := by
          apply sum_le_sum
          intro i hi
          split_ifs with h
          · exact (abs_add_le _ _).trans (add_le_add (bound _) (bound _))
          · obtain ⟨hs, he⟩ := good i hi h
            simp [v, hs, mem i (σ i) he]
        _ = ∑ _i ∈ (range n).filter (· ∈ bad n), (M+M) := by rw [sum_filter]
        _ ≤ ∑ _i ∈ bad n, (M+M) := by
          apply sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2)
          exact fun _ _ _ => add_nonneg nonneg nonneg
        _ = _ := by simp [mul_add]
    rw [sum_add_distrib, perm, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at sumB
    linarith
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hlim := rare.mul_const M
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => abs_nonneg _) ?_
  intro n
  dsimp only [Function.comp_apply]
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (control n) (Nat.cast_nonneg _)

