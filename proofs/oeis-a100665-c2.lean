import OMAStatements.S_oeis_a100665_c2

open OMA.S_oeis_a100665_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a100665_c2.main := by
  intro m k hm hmk b c g hb hc hg0 hg1 hgstep x hx h
  have hpos : 0 < 1 / x := one_div_pos.mpr hx
  have hlt (n : ℕ) (hn : k ≤ n) (i : Fin m) : n - (i.val + 1) < n := by
    have hp : 0 < n := lt_of_lt_of_le hm (hmk.trans hn)
    omega
  have hg (n : ℕ) : 0 ≤ g n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : k ≤ n
      · rw [hgstep n hn]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (hb i).le (Real.rpow_nonneg (ih _ (hlt n hn i)) _)
      · by_cases hz : n = 0
        · subst n
          rw [hg0]
        · rw [hg1 n (by omega) (by omega)]
          exact zero_le_one
  have hgroot0 : g 0 ^ (1 / x) = 0 := by
    rw [hg0, Real.zero_rpow hpos.ne']
  have hgroot1 (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
      g j ^ (1 / x) = 1 := by
    rw [hg1 j hj hjk, Real.one_rpow]
  have hterm (a d : ℝ) (ha : 0 ≤ a) :
      ((a ^ (1 / x)) ^ d) ^ x = a ^ d := by
    rw [← Real.rpow_mul ha, ← Real.rpow_mul ha]
    congr 1
    field_simp [hx.ne']
  have hgrootstep (n : ℕ) (hn : k ≤ n) :
      g n ^ (1 / x) =
        (∑ i, b i * ((g (n - (i.val + 1)) ^ (1 / x)) ^ c i) ^ x) ^ (1 / x) := by
    conv_lhs => rw [hgstep n hn]
    simp only [hterm _ _ (hg _)]
  constructor
  · rintro ⟨hh0, hh1, hhstep⟩
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : k ≤ n
      · rw [hhstep n hn, hgrootstep n hn]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [ih _ (hlt n hn i)]
      · by_cases hz : n = 0
        · subst n
          rw [hh0, hgroot0]
        · have hj : 1 ≤ n := by omega
          have hjk : n < k := by omega
          rw [hh1 n hj hjk, hgroot1 n hj hjk]
  · rintro rfl
    exact ⟨hgroot0, hgroot1, hgrootstep⟩
