import OMAStatements.S_oeis_a185392_c2

noncomputable section
open OMA.S_oeis_a185392_c2 Real Filter Topology Finset
private def E (n : ℕ) : ℝ := exp (harmonic n)
private abbrev C (n : ℕ) := ⌈E n⌉₊

private lemma stepE (n : ℕ) : E (n+1) = E n * exp (1 / (n+1)) := by
  simp [E, harmonic_succ, exp_add]

private lemma anti : Antitone fun n : ℕ => E n / (1/2+1*n) := antitone_nat_of_succ_le fun n => by
  have h' : 1/(n+1 : ℝ) < 2 := by rw [div_lt_iff₀] <;> norm_cast <;> omega
  have h := exp_le_two_add_div_two_sub (by positivity) h'
  rw [le_div_iff₀ (sub_pos.2 h')] at h
  field_simp at h
  rw [stepE, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (exp_pos _).le

private lemma mono : Monotone fun n : ℕ => E (n+1) / (3/2+n+1/(8*n+8)) := monotone_nat_of_le_succ fun n => by
  rw [stepE (n+1), div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (quadratic_le_exp_of_nonneg (by positivity)) (by positivity))) (exp_pos _).le
  simp
  field_simp
  nlinarith

private lemma jumps (n : ℕ) : C n + 1 ≤ C (n+1) ∧ C (n+1) ≤ C n + 2 := by
  have h0 : 0 ≤ E n := (exp_pos _).le
  have h2 := (anti n.zero_le).trans_eq (show _ = (2:ℝ) by norm_num [E])
  have h3 := anti n.le_succ
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 := div_mul_cancel₀ (E n) (show (1/2+1*n : ℝ) ≠ 0 by positivity)
  have h5 : 1 ≤ E n * (1/(n+1)) := by
    field_simp
    exact_mod_cast (log_le_iff_le_exp (by positivity)).1 (log_add_one_le_harmonic n)
  rw [← Nat.ceil_add_one h0, ← Nat.ceil_add_ofNat h0 2]
  refine ⟨Nat.ceil_mono ?_, Nat.ceil_mono ?_⟩
  · rw [stepE]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (1/(n+1 : ℝ))) h0]
  · push_cast at h3
    linarith

private lemma gap_cases (n : ℕ) : (gap n = 2 ∨ gap n = 3) ∧ gap n + C (n+1) = C (n+1+1) + 1 := by
  have h : gap n = n+1+1+C (n+1+1)-2 - (n+1+C (n+1)-2) := rfl
  have := jumps n
  have := jumps (n+1)
  omega

private lemma totals (n : ℕ) : countGap 3 n + C 1 + n = C (n+1) ∧ countGap 2 n + countGap 3 n = n := by
  induction n with
  | zero => simp [countGap]
  | succ n ih =>
    have := gap_cases n
    simp only [countGap, card_filter, sum_range_succ] at ih ⊢
    split_ifs <;> omega

private def A : ℝ := ⨅ n : ℕ, E n / (1/2+1*n)

theorem OMA.solution : type_of% @OMA.S_oeis_a185392_c2.main := by
  have t (a c : ℝ) := tendsto_add_mul_div_add_mul_atTop_nhds a (1/2) c one_ne_zero
  have bdd : BddBelow (Set.range fun n : ℕ => E n / (1/2+1*n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; unfold E; positivity⟩
  have hu : Tendsto _ atTop (𝓝 A) := tendsto_atTop_ciInf anti bdd
  have h1 : (15.14:ℝ) ≤ E 8 ∧ E 8 ≤ 15.15 := by
    rw [show E 8 = exp (761/1120) ^ 4 by norm_num [E, harmonic_succ, ← exp_nat_mul]]
    have hb := abs_le.1 (exp_bound (x := 761/1120) (n := 9) (by norm_num) (by norm_num))
    norm_num [sum_range_succ, Nat.factorial] at hb
    exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (sub_le_iff_le_add.2 hb.1) 4),
      (pow_le_pow_left₀ (exp_pos _).le hb.2 4).trans (by norm_num)⟩
  have h8 : A ≤ 1.7824 := (ciInf_le bdd 8).trans (by norm_num; linarith)
  have h7 : 1.7779 ≤ A := le_ciInf fun n => by
    refine le_trans (le_trans (le_trans ?_ (mono (by omega : 7 ≤ n+7)))
      (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) ?_)) (anti (by omega : n ≤ n+8))
    · norm_num; linarith
    · push_cast
      linarith [show (0:ℝ) ≤ 1/(8*(n+7)+8) by positivity]
  have hx := ((tendsto_nat_ceil_div_atTop.comp (show Tendsto E atTop atTop from
    tendsto_exp_atTop.comp (by simpa [harmonic] using tendsto_sum_range_one_div_nat_succ_atTop))).mul
    hu).congr fun n => div_mul_div_cancel₀ (exp_pos _).ne'
  have hr := ((hx.sub (t (C 1 - 1) 1)).div ((t (C 1 - 2) 2).sub hx) (by intro; linarith)).comp
    (tendsto_add_atTop_nat 1)
  refine ⟨fun i => (gap_cases i).1, _, ?_, ?_, hr.congr fun n => ?_⟩
  · rw [lt_div_iff₀] <;> linarith
  · rw [div_lt_iff₀] <;> linarith
  · dsimp
    rw [div_sub_div_same, div_sub_div_same, div_div_div_cancel_right₀ (by positivity)]
    obtain ⟨h, h'⟩ := totals n
    rify at h h'
    push_cast
    congr 1 <;> linarith
end
