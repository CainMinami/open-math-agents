import OMAStatements.S_oeis_a288934_c2

open OMA.S_oeis_a288934_c2 Filter Topology

private theorem fullBlock (k : ℕ) :
    k + 1 ≤ (widths k).length ∧
    2 * (widths k).sum = 3 * (widths k).length + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [widths, List.length_append, List.length_cons, List.length_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    omega

private theorem prefixBound (k m : ℕ) (h : m ≤ (widths k).length) :
    let s := ((widths k).take m).sum
    3 * m ≤ 2 * s ∧ s ≤ 2 * m ∧
    (2 * (s : ℝ) - 3 * m)^2 ≤ 2 * m := by
  induction k generalizing m with
  | zero =>
    simp [widths] at h
    interval_cases m <;> norm_num [widths]
  | succ k ih =>
    dsimp only
    obtain ⟨hl, hs⟩ := fullBlock k
    by_cases he : m = (widths (k+1)).length
    · rw [he, List.take_length]
      obtain ⟨hp, hf⟩ := fullBlock (k+1)
      refine ⟨by omega, by omega, ?_⟩
      have hf' : 2 * ((widths (k+1)).sum : ℝ) = 3 * (widths (k+1)).length + 1 := by
        exact_mod_cast hf
      have hp' : (1 : ℝ) ≤ (widths (k+1)).length := by exact_mod_cast (show 1 ≤ (widths (k+1)).length by omega)
      rw [hf']
      nlinarith
    simp only [widths, List.length_append, List.length_cons, List.length_nil] at h he
    rw [widths]
    by_cases hm : m ≤ (widths k).length
    · rw [List.take_append_of_le_length hm]
      exact ih m hm
    let r := m - (widths k).length
    have hr : r ≤ (widths k).length := by unfold r; omega
    rw [List.take_append, List.take_of_length_le (lt_of_not_ge hm).le,
      List.take_append_of_le_length hr, List.sum_append]
    obtain ⟨ha, hb, hc⟩ := ih r hr
    have eq : m = (widths k).length + r := by unfold r; omega
    refine ⟨by omega, by omega, ?_⟩
    have hs' : 2 * ((widths k).sum : ℝ) = 3 * (widths k).length + 1 := by exact_mod_cast hs
    have eq' : (m : ℝ) = (widths k).length + (r : ℝ) := by exact_mod_cast eq
    have gap : (r : ℝ) + 1 ≤ (widths k).length ∨ r = (widths k).length := by
      rcases hr.eq_or_lt with e | e
      · exact Or.inr e
      · left; exact_mod_cast e
    rw [Nat.cast_add]
    change (2 * (((widths k).sum : ℝ) + ↑((widths k).take r).sum) - 3 * m)^2 ≤ _
    rcases gap with g | g
    · rw [mul_add, hs', eq']
      nlinarith [sq_nonneg (2 * (((widths k).take r).sum : ℝ) - 3 * r - 1)]
    · rw [g, List.take_length, eq', g]
      have hl' : (1 : ℝ) ≤ (widths k).length := by exact_mod_cast (show 1 ≤ (widths k).length by omega)
      rw [mul_add, hs']
      nlinarith

private theorem estimates (n : ℕ) (hn : 1 ≤ n) :
    3 * (n : ℝ) - 1 ≤ 2 * a n ∧ (a n : ℝ) ≤ 2 * n - 1 ∧
    (2 * (a n : ℝ) - 3 * n)^2 ≤ 2 * n := by
  obtain ⟨hl, _⟩ := fullBlock n
  obtain ⟨ha, hb, hc⟩ := prefixBound n (n-1) (by omega)
  have lo : 3 * (n : ℝ) ≤ 2 * a n + 1 := by
    exact_mod_cast (show 3*n ≤ 2*a n + 1 by unfold a; omega)
  have hi : (a n : ℝ) + 1 ≤ 2 * n := by
    exact_mod_cast (show a n + 1 ≤ 2*n by unfold a; omega)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Nat.cast_sub hn, Nat.cast_one] at hc
  unfold a at lo ⊢
  rw [Nat.cast_add, Nat.cast_one] at lo ⊢
  nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a288934_c2.main := by
  refine ⟨Metric.tendsto_atTop.mpr ?_, by norm_num [a], ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε^2)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht : 1 / ε^2 < (n : ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
    have ht' := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp ht) hn'
    have he := (estimates n (by omega)).2.2
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
      nlinarith [mul_pos hε hn']
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
      nlinarith [mul_pos hε hn']
  · intro n hn
    obtain ⟨lo, hi, _⟩ := estimates n (by omega)
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℝ) < n := by linarith
    constructor
    · have hu : (a n : ℝ) / n < 13 / 6 := (div_lt_iff₀ hp).mpr (by linarith)
      linarith
    · have hl : 1 < (a n : ℝ) / n := (lt_div_iff₀ hp).mpr (by linarith)
      linarith
