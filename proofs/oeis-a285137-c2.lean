import OMAStatements.S_oeis_a285137_c2

namespace OMA.S_oeis_a285137_c2

private theorem counts (w : List Bool) :
    (expand w).count false + 2 * w.count false = 6 * w.length ∧
    (expand w).length + 4 * w.count false = 10 * w.length ∧
    w.count false ≤ w.length := by
  induction w with
  | nil => simp [expand]
  | cons b w ih =>
    cases b <;> simp [expand, sigma] at * <;> omega

private theorem nextPrefix (k : ℕ) :
    ∃ t, block (k+2) = block (k+1) ++ [false, false, false] ++ t := by
  induction k with
  | zero => exact ⟨(block 2).drop 13, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨[true,true,false] ++ expand [false,false] ++ expand t, ?_⟩
    conv => lhs; rw [block, ht]
    conv => rhs; lhs; lhs; rw [block]
    simp [expand, List.flatMap_append, sigma]

private theorem growth (k : ℕ) :
    k + 1 ≤ (block (k+1)).count false := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [block]
    have h := counts (block (k+1))
    omega

private theorem lower (k : ℕ) (s : ℝ) (hs : s^2 = 1/3)
    (hl : 57/100 < s) (hu : s < 2/3) :
    -(3/5) ≤ ((block (k+1)).count false : ℝ) * (1+s) -
      ((block (k+1)).length : ℝ) := by
  induction k with
  | zero =>
    change -(3/5) ≤ (↑(6 : ℕ) : ℝ) * (1+s) - ↑(10 : ℕ)
    push_cast
    linarith
  | succ k ih =>
    rw [block]
    generalize block (k+1) = w at *
    obtain ⟨hz, hn, _⟩ := counts w
    have z : ((expand w).count false : ℝ) + 2 * (w.count false : ℝ) =
        6 * (w.length : ℝ) := by exact_mod_cast hz
    have l : ((expand w).length : ℝ) + 4 * (w.count false : ℝ) =
        10 * (w.length : ℝ) := by exact_mod_cast hn
    have hp := mul_le_mul_of_nonneg_left ih (show 0 ≤ 4-6*s by linarith)
    linarith only [hp, hl, l, z, congrArg (· * s) z,
      congrArg (· * (w.count false : ℝ)) hs]

theorem late_failure (N : ℕ) :
    ∃ (k : ℕ) (w t : List Bool), block k = w ++ (false :: t) ∧
      N < rankZero w ∧ 1 < errorAt w := by
  obtain ⟨t, ht⟩ := nextPrefix N
  refine ⟨N+2, block (N+1) ++ [false,false], t, ?_, ?_, ?_⟩
  · simpa using ht
  · simp [rankZero]
    have := growth N
    omega
  · let s : ℝ := Real.sqrt (1/3)
    have hs : s^2 = 1/3 := Real.sq_sqrt (by norm_num)
    have h0 : 0 ≤ s := Real.sqrt_nonneg _
    have hl : 57/100 < s := by nlinarith
    have hu : s < 2/3 := by nlinarith
    have h := lower N s hs hl hu
    simp [errorAt, rankZero]
    unfold s at *
    simp at h hl
    linarith

end OMA.S_oeis_a285137_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285137_c2.main) := by
  intro h
  obtain ⟨k, w, t, he, _, hf⟩ := OMA.S_oeis_a285137_c2.late_failure 100
  exact (not_lt_of_ge hf.le) (h k w t he).2
