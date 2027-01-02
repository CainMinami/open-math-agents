import OMAStatements.S_mo_447455_c2

open OMA.S_mo_447455_c2

theorem OMA.solution : type_of% @OMA.S_mo_447455_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu0 hu1 hrec n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · rw [hu0]; norm_num
      · rw [hu1, hu0]; norm_num
      · have ih0 := ih n (by omega)
        have ih1 := ih (n + 1) (by omega)
        have hstep := hrec n
        rw [ih0, ih1] at hstep
        have hpos : ((n : ℚ) + 2) ^ 7 ≠ 0 := by positivity
        apply mul_left_cancel₀ hpos
        rw [hstep]
        dsimp only [Q7]
        push_cast
        ring
  · intro n
    dsimp only [fa]
    have hfac1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfac2 : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, hfac1]
      push_cast
      ring
    rw [hfac2, hfac1]
    push_cast
    ring
  · intro x
    refine ⟨by ring, by ring, by ring, ?_, ?_⟩
    · have hs : Real.sqrt (1 / 6) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [hs]
      ring
    · have hs : Real.sqrt (1 / 12) ^ 2 = 1 / 12 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [hs]
      ring
