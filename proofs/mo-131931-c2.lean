import OMAStatements.S_mo_131931_c2

open OMA.S_mo_131931_c2

private theorem error_formula (k n : ℕ) (hk : 0 < k)
    (h : n ^ 2 = 1872 * k ^ 2 + 1) :
    0 < gap k n ∧ gap k n < 1 / (2 * (n : ℝ) - 1) ∧
    1 / gap k n = 2 * (n : ℝ) - gap k n := by
  have hn : (1 : ℝ) ≤ n := by
    have hp : 1 ≤ n := by nlinarith
    exact_mod_cast hp
  have he : (n : ℝ) ^ 2 = 1872 * (k : ℝ) ^ 2 + 1 := by exact_mod_cast h
  unfold gap
  set d := Real.sqrt ((12 * (3 * (k : ℝ))) ^ 2 + (12 * (2 * (k : ℝ))) ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : (n : ℝ) ^ 2 = d ^ 2 + 1 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hp : 0 < (n : ℝ) - d := by nlinarith
  have hprod : ((n : ℝ) - d) * (n + d) = 1 := by nlinarith
  have hsmall : (n : ℝ) - d < 1 := by
    have hd' : 0 < d := by unfold d; positivity
    nlinarith [mul_pos hp (show 0 < (n : ℝ) + d - 1 by linarith)]
  refine ⟨hp, (lt_div_iff₀ (by linarith : 0 < 2 * (n : ℝ) - 1)).2 ?_,
    (div_eq_iff hp.ne').2 ?_⟩
  · nlinarith [mul_pos hp (show 0 < 1 - ((n : ℝ) - d) by linarith)]
  · nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_131931_c2.main := by
  have seed : (649 : ℕ) ^ 2 = 1872 * 15 ^ 2 + 1 := by norm_num
  obtain ⟨hp, hb, he⟩ := error_formula 15 649 (by decide) seed
  norm_num at hb he
  rw [← one_div] at he
  refine ⟨?_, error_formula, seed, hp, by linarith, by linarith, ?_⟩
  · intro B
    induction B with
    | zero => exact ⟨15, 649, by decide, seed⟩
    | succ B ih =>
      obtain ⟨k, n, hk, hn⟩ := ih
      refine ⟨15 * n + 649 * k, 649 * n + 28080 * k, by omega, ?_⟩
      nlinarith
  · intro f hf _
    have ht : 0 < (1 : ℝ) / (24073 + f) := by positivity
    linarith
