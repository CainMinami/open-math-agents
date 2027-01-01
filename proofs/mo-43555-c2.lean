import OMAStatements.S_mo_43555_c2

open OMA.S_mo_43555_c2

private theorem splitKL {n : ℕ} (p : Fin n → ℝ) (h : List (Fin n)) (b : Fin n) :
    kl p (freq (b :: h)) =
      (∑ j, term ((h.count j : ℝ) / (h.length + 1 : ℝ)) (p j)) + gain p h b := by
  unfold kl
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · simp [gain, freq]
  · intro j _ hj
    simp [freq, Ne.symm hj]
  · simp

private theorem logs : 4 * Real.log 2 < 3 * Real.log 3 := by
  have h := Real.log_lt_log (show (0 : ℝ) < 2^4 by norm_num)
    (show (2 : ℝ)^4 < 3^3 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

private theorem strictKL : kl input (output 2) < kl input (output 1) := by
  norm_num +decide [kl, term, input, output, sample, past, freq, Fin.sum_univ_succ, List.count_cons]
  linarith [logs]

private theorem better : privacy 1 < privacy 2 := by
  norm_num +decide [privacy, joint, term, output, sample, past, freq, Fin.sum_univ_succ, List.count_cons]
  have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2^2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  norm_num [Real.log_div]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_43555_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, better, ?_⟩
  · intro n p h a ms T B _ _ _ _ hex
    classical
    let s := Finset.univ.filter (legal h a ms T B)
    obtain ⟨d, hd⟩ := hex
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s (gain p h)
      (show s.Nonempty from ⟨d, by simp [s, hd]⟩)
    have hg : ∀ c, legal h a ms T B c → gain p h c ≤ gain p h b :=
      fun c hc => hmax c (by simp [s, hc])
    refine ⟨b, (Finset.mem_filter.mp hb).2, hg, ?_, ?_⟩
    · intro c hc
      rw [splitKL, splitKL]
      exact add_le_add le_rfl (hg c hc)
    intro c
    rw [splitKL, splitKL, add_sub_add_left_eq_sub]
  · intro j
    fin_cases j <;> norm_num +decide [input, freq, sample, past, List.count_cons]
  · norm_num +decide [input, freq, sample, past, List.count_cons, Fin.sum_univ_succ]
  · decide
  · intro b
    refine ⟨?_, ?_, fun hu => ?_⟩
    · fin_cases b <;> norm_num +decide [legal, cost, past, Fin.le_def]
    · fin_cases b <;> norm_num +decide [output, freq, sample, past, List.count_cons, Fin.sum_univ_succ]
    · specialize hu 0
      fin_cases b <;> norm_num +decide [output, freq, sample, past, List.count_cons] at hu
  · intro b hb
    fin_cases b
    · norm_num +decide [kl, term, input, output, sample, past, freq, Fin.sum_univ_succ, List.count_cons]
      norm_num [Real.log_div]
      linarith [logs, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    · exact (hb rfl).elim
    · exact strictKL
  · intro l
    unfold lagrangian
    rw [deriv_const_add, deriv_mul_const, deriv_id'']
    norm_num +decide [cost, past]
    exact differentiableAt_id
