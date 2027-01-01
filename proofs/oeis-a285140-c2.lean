import OMAStatements.S_oeis_a285140_c2

open OMA.S_oeis_a285140_c2

namespace ZeroWord

private theorem distribute (m : ℕ) (u v : List Bool) :
    substWord^[m] (u ++ v) = substWord^[m] u ++ substWord^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    simp [substWord]

private theorem doublePrefix (k : ℕ) :
    ∃ v, word (k+1) = word k ++ (word k ++ v) := by
  refine ⟨substWord^[2*k] [true,false,true,false], ?_⟩
  unfold word
  rw [Nat.mul_succ, Function.iterate_add_apply]
  change substWord^[2*k] ([false] ++ ([false] ++ [true,false,true,false])) = _
  rw [distribute, distribute]

private theorem starts (k : ℕ) : ∃ v, word (k+1) = false :: false :: v := by
  induction k with
  | zero => exact ⟨[true,false,true,false], rfl⟩
  | succ k ih =>
    obtain ⟨v,h⟩ := doublePrefix (k+1)
    obtain ⟨u,g⟩ := ih
    rw [h,g]
    exact ⟨_, rfl⟩

private theorem grows (k : ℕ) : k+1 ≤ (word k).count false := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨v,h⟩ := doublePrefix k
    rw [h, List.count_append, List.count_append]
    omega

noncomputable def D (w : List Bool) : ℝ :=
  (w.count false : ℝ) * ((3 + Real.sqrt 3) / 3) - w.length

private theorem scale (w : List Bool) :
    D (substWord w) = (1 - Real.sqrt 3) * D w := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  induction w with
  | nil => simp [D, substWord]
  | cons b w ih =>
    unfold D substWord at *
    cases b <;> simp at ih ⊢ <;> linarith

private theorem positiveD (k : ℕ) : 0 ≤ D (word k) := by
  induction k with
  | zero =>
    change 0 ≤ D [false]
    norm_num [D]
    linarith [Real.sqrt_nonneg 3]
  | succ k ih =>
    unfold word at *
    rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, Function.iterate_add_apply]
    change 0 ≤ D (substWord (substWord _))
    rw [scale, scale, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) ih

theorem violations (N : ℕ) : ∃ n p : ℕ, N < n ∧ IsPosition n p ∧
    1 < (n : ℝ) * ((3 + Real.sqrt 3) / 3) - p := by
  obtain ⟨v,h⟩ := doublePrefix (N+1)
  obtain ⟨u,g⟩ := starts N
  refine ⟨(word (N+1)).count false + 2, (word (N+1)).length + 2,
    by have := grows (N+1); omega, ?_, ?_⟩
  · refine ⟨N+1+1, word (N+1) ++ [false], u ++ v, ?_, ?_, ?_⟩
    · rw [h,g]
      simp
    · simp [Nat.add_assoc]
    · simp [Nat.add_assoc]
  · have hd := positiveD (N+1)
    unfold D at hd
    have hs : (3:ℝ)/2 < Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    push_cast
    linarith

end ZeroWord

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285140_c2.main) := by
  intro h
  obtain ⟨n,p,hn,hp,he⟩ := ZeroWord.violations 100
  exact (not_lt_of_ge he.le) (h n p (by omega) hp).2
