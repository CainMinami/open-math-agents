import OMAStatements.S_mo_262924_c2

open OMA.S_mo_262924_c2 Real

private lemma decay (t : ℝ) : t * exp (-t) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos t)]
  linarith [add_one_le_exp t]

private noncomputable def amp (k m : ℕ) (t : ℝ) :=
  exp (-(((m : ℝ) + 1) * t)) * exp (-t) ^ k

private lemma small (k m : ℕ) (x : Pos) :
    |(1 : ℝ) - signal k (amp k m) x| ≤ 1 / ((m : ℝ) + 1) := by
  have hx := x.property
  let M : ℝ := (m : ℝ) + 1
  have hM : 0 < M := by unfold M; positivity
  have h₁ : exp (-1 / x.val) ≤ x.val := by
    rw [neg_div, one_div]
    have h := decay (1 / x.val)
    rw [one_div, inv_mul_le_iff₀ hx, mul_one] at h
    exact h
  have h₂ : x.val * exp (-(M * x.val)) ≤ 1 / M := by
    rw [le_div_iff₀ hM]
    rw [mul_comm _ M, ← mul_assoc]
    exact decay _
  have h₃ : (x.val * exp (-x.val)) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) (decay _)
  unfold signal amp
  rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ = exp (-1 / x.val) * exp (-(M * x.val)) * (x.val * exp (-x.val)) ^ k := by
      unfold M
      rw [mul_pow]
      ring
    _ ≤ x.val * exp (-(M * x.val)) * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; exact h₂

private lemma approxRat (y ε : ℝ) (h : 0 < ε) : ∃ r : ℚ, |(r : ℝ) - y| ≤ ε := by
  obtain ⟨r, hr, hs⟩ := exists_rat_btwn (show y < y + ε by linarith)
  exact ⟨r, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_262924_c2.main := by
  rintro k ⟨A, fin, acc⟩
  let q : Oracle := fun _ _ => 1
  have hq : Valid k (fun _ => 0) q := by
    refine ⟨by intro t _; exact analyticAt_const, fun n x => ?_⟩
    simp only [q, Rat.cast_one, signal, mul_zero, add_zero, sub_self, abs_zero]
    positivity
  obtain ⟨m, hm⟩ := fin _ _ hq
  choose b hb using fun (n : ℕ) (x : Pos) =>
    approxRat (signal k (amp k m) x) (1 / ((n : ℝ) + 1)) (by positivity)
  let r : Oracle := fun n x => if n ≤ m then 1 else b n x
  have hr : Valid k (amp k m) r := by
    refine ⟨?_, fun n x => ?_⟩
    · intro t _
      have hi : AnalyticAt ℝ (fun u : ℝ => u) t := analyticAt_id
      have hc : AnalyticAt ℝ (fun _ : ℝ => (m : ℝ) + 1) t := analyticAt_const
      exact (hc.mul hi).neg.rexp'.mul (hi.neg.rexp'.pow k)
    unfold r
    split
    next h =>
      rw [Rat.cast_one]
      exact (small k m x).trans (by gcongr)
    next => exact hb n x
  have he := hm _ _ hr (by intro n hn x; simp [q, r, hn])
  have ha := (abs_le.mp (acc _ _ hq)).2
  have hd := (abs_le.mp (acc _ _ hr)).1
  simp only [amp, mul_zero, neg_zero, exp_zero, one_pow, mul_one] at hd
  linarith
