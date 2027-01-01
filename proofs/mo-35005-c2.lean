import OMAStatements.S_mo_35005_c2

open OMA.S_mo_35005_c2 Filter Topology

namespace ClenshawExample

variable {p : ℕ}

private lemma exactRound {x : ℝ} (h : Binary p x) : Nearest p x x := by
  refine ⟨h, fun z _ hz => ?_⟩
  simpa using abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hz) : x - z ≠ 0)

private lemma small (hp : 3 ≤ p) (m : ℤ) (hm : |(m : ℝ)| ≤ 3) (i : ℕ) :
    Binary p ((m : ℝ) * 2^i) := by
  refine ⟨m, i, ?_, by simp⟩
  have h : (2 : ℝ)^3 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp
  linarith

private lemma power (hp : 3 ≤ p) (i : ℕ) : Binary p ((2 : ℝ)^i) := by
  simpa using small hp 1 (by norm_num) i

private lemma half (hp : 3 ≤ p) : Binary p (1/2) := by
  refine ⟨1, -1, ?_, by norm_num⟩
  have h : (2 : ℝ)^3 ≤ 2^p := pow_le_pow_right₀ (by norm_num) hp
  norm_num
  linarith

private lemma lost (hp : 3 ≤ p) :
    Nearest p ((2 : ℝ)^p + 1/2) (2^p) := by
  refine ⟨power hp p, ?_⟩
  rintro z ⟨m, e, hm, rfl⟩ hn
  have gap : (m : ℝ) * 2^e < (2 : ℝ)^p ∨ (2 : ℝ)^p + 2 ≤ (m : ℝ) * 2^e := by
    rcases le_or_gt e 0 with he | he
    · left
      have h : (2 : ℝ)^e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) he
      calc
        _ ≤ |(m : ℝ)| * (2 : ℝ)^e := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |(m : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) h
        _ < _ := hm
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, e = (↑(i+1 : ℕ) : ℤ) := ⟨e.toNat - 1, by omega⟩
      rw [hi, zpow_natCast] at hn ⊢
      have hne : m * 2^(i+1) ≠ (2 : ℤ)^p := by exact_mod_cast hn
      have hi' : m * 2^(i+1) < (2 : ℤ)^p ∨ (2 : ℤ)^p + 2 ≤ m * 2^(i+1) := by
        have hpe : p = p - 1 + 1 := by omega
        rw [hpe, pow_succ, pow_succ, ← mul_assoc] at hne ⊢
        omega
      exact_mod_cast hi'
  rw [add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  rcases gap with h | h
  · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private noncomputable def coeff (p k : ℕ) : ℝ :=
  if k = 1 then 1/2 else if k = p then -1 else if k = p+1 then 1 else 0

private def aux (p k : ℕ) : ℝ :=
  if k ≤ p+1 then 2^(p+1-k) else 0

private lemma run (hp : 3 ≤ p) :
    Clenshaw p (p+1) (fun _ => 3) (fun _ => -2) (coeff p) (fun _ => 1) 0 := by
  have z : Binary p 0 := by simpa using small hp 0 (by norm_num) 0
  have o : Binary p 1 := by simpa using power hp 0
  have t : Binary p 2 := by simpa using power hp 1
  have three : Binary p 3 := by simpa using small hp 3 (by norm_num) 0
  have neg (i : ℕ) : Binary p (-2 * 2^i) := by
    simpa using small hp (-2) (by norm_num) i
  have pos (i : ℕ) : Binary p (3 * 2^i) := by
    simpa using small hp 3 (by norm_num) i
  refine ⟨aux p, by simp [aux], by simp [aux], ?_, ?_⟩
  · intro k hk hkn
    by_cases htop : k = p+1
    · subst k
      refine ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩
      · simpa [aux] using exactRound z
      · simpa [aux] using exactRound z
      · simpa using exactRound z
      · simpa [aux, coeff, show p ≠ 0 by omega] using exactRound o
    by_cases hpen : k = p
    · subst k
      refine ⟨3, 0, 3, ?_, ?_, ?_, ?_⟩
      · simpa [aux] using exactRound three
      · simpa [aux] using exactRound z
      · simpa using exactRound three
      · norm_num [aux, coeff, show p ≠ 1 by omega]
        exact exactRound t
    let i := p-k-1
    have e₁ : aux p (k+1) = 2^(i+1) := by
      rw [aux, if_pos (by omega), show p+1-(k+1) = i+1 by omega]
    have e₂ : aux p (k+2) = 2^i := by
      rw [aux, if_pos (by omega), show p+1-(k+2) = i by omega]
    have e₀ : aux p k = 2^(i+2) := by
      rw [aux, if_pos hkn, show p+1-k = i+2 by omega]
    rw [e₁, e₂, e₀]
    refine ⟨_, _, 2^(i+2), exactRound (pos (i+1)), exactRound (neg i), ?_, ?_⟩
    · rw [show (3 : ℝ) * 2^(i+1) + -2 * 2^i = 2^(i+2) by ring]
      exact exactRound (power hp (i+2))
    · by_cases hk1 : k = 1
      · rw [show i+2 = p by omega, coeff, if_pos hk1]
        exact lost hp
      · simp only [coeff, if_neg hk1, if_neg hpen, if_neg htop, add_zero]
        exact exactRound (power hp (i+2))
  · have e : aux p 2 = 2^(p-1) := by
      rw [aux, if_pos (by omega), show p+1-2 = p-1 by omega]
    have h : Binary p (-(2^p)) := by simpa using small hp (-1) (by norm_num) p
    refine ⟨2^p, -(2^p), -(2^p), -(2^p), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [aux] using exactRound (power hp p)
    · rw [e, show (-2 : ℝ) * 2^(p-1) = -(2^p) by
        rw [neg_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]]
      exact exactRound h
    · simpa [coeff, show 0 ≠ p by omega] using exactRound h
    · simpa using exactRound h
    · simpa using exactRound z

end ClenshawExample

open ClenshawExample

theorem OMA.solution : type_of% @OMA.S_mo_35005_c2.main := by
  refine ⟨fun _ => 3, fun _ => -2, fun _ => 1, fun k => 2^k,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k _
    norm_num
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  · intro k
    exact ⟨by norm_num, one_ne_zero, by positivity⟩
  · simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  intro p hp
  refine ⟨coeff p, ?_, ?_, ?_, run hp⟩
  · intro k
    refine ⟨by simpa using small hp 3 (by norm_num) 0,
      by simpa using small hp (-2) (by norm_num) 0,
      by simpa using power hp 0, ?_⟩
    unfold coeff
    split
    · exact half hp
    split
    · simpa using small hp (-1) (by norm_num) 0
    split
    · simpa using power hp 0
    · simpa using small hp 0 (by norm_num) 0
  all_goals
    have low : ∀ k ∈ Finset.range p, coeff p k = if k = 1 then 1/2 else 0 := by
      intro k hk
      have h := Finset.mem_range.mp hk
      simp [coeff, show k ≠ p by omega, show k ≠ p+1 by omega]
    have last : coeff p (p+1) = 1 := by simp [coeff, show p ≠ 0 by omega]
    have pen : coeff p p = -1 := by simp [coeff, show p ≠ 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, last, pen]
    simp only [mul_one]
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) (by
      intro k hk hne
      simp [low k hk, hne])]
    norm_num [coeff]
