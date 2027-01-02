import OMAStatements.S_oeis_a383283_c2

open OMA.S_oeis_a383283_c2

private def bound (v : ℕ × ℕ) : Prop := 3 * v.2 ≤ v.1

private theorem combine_bound {u v : ℕ × ℕ} (hu : bound u) (hv : bound v)
    (c : ℕ) : bound (combine u v c) := by
  unfold bound at *
  change 3 * (u.2 + c * v.2) ≤ u.1 + c * v.1
  rw [Nat.mul_add, Nat.mul_left_comm 3 c]
  exact Nat.add_le_add hu (Nat.mul_le_mul_left c hv)

private theorem bounds (n : ℕ) :
    bound (consecutive n).1 ∧ bound (consecutive n).2 := by
  induction n with
  | zero => simp [bound, consecutive]
  | succ n ih =>
    rw [consecutive]
    exact ⟨ih.2, combine_bound ih.1 ih.2 _⟩

private theorem lower {p : ℕ} (h : IsPiConvOrSemiconvNum p) : 3 ≤ p := by
  obtain ⟨n, q, hq, he⟩ := h
  obtain ⟨hu, hv⟩ := bounds n
  have hb : bound (p, q) := by
    rcases he with e | ⟨c, _, _, e⟩
    · rw [e]
      exact hv
    · rw [e]
      exact combine_bound hu hv c
  change 3 * q ≤ p at hb
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383283_c2.main) := by
  intro h
  have h₀ : IsRecordLow 0 := by intro j hj; omega
  have h₁ : IsRecordLow 1 := by
    intro j hj
    have : j = 0 := by omega
    subst j
    have hp := Real.pi_gt_three
    have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simpa [abs_of_pos hc] using
      (Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, by linarith⟩)
        (show (1 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith⟩)
        zero_lt_one)
  obtain ⟨m, p, hm, hp, e⟩ := h 0 1 (by decide) h₀ h₁ (by intros; omega)
  have hmp := Nat.mul_le_mul_right p (show 1 ≤ m from hm)
  rw [one_mul] at hmp
  have := lower hp
  omega
