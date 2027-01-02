import OMAStatements.S_oeis_a379153

-- Credit: @kumagi
-- The Delannoy growth question also occurs in @para1lel's pending R1 (#258122).
-- Here we prove the growth bound outright and allow exceptional rows of bits.
namespace OMA.R_oeis_a379153_R2

open Filter Topology Finset
open OMA.S_oeis_a379153 (apery a)

/-- Explicit finite bound on binary lengths, proved below. -/
def H1 : Prop := ∀ n : ℕ,
    |((Nat.digits 2 (apery n)).length : ℝ) * Real.log 2 -
      4 * (n : ℝ) * Real.log (Real.sqrt 2 + 1)| ≤
      3 * Real.log ((n : ℝ) + 1) + Real.log 2

/-- Total squared excess of ones over zeros, allowing sparse exceptional rows. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m,
    (2 * (a n : ℝ) - (Nat.digits 2 (apery n)).length)^2) / (m : ℝ)^3) atTop (𝓝 0)

lemma triangle (n : ℕ) :
    (∑ k ∈ range (n+1), n.choose k * (n+k).choose k) =
      ∑ i ∈ range (n+1), n.choose i ^ 2 * 2^(n-i) := by
  calc
    _ = ∑ k ∈ Ico 0 (n+1), ∑ i ∈ Ico 0 (k+1),
        n.choose i ^ 2 * (n-i).choose (k-i) := by
      simp only [← range_eq_Ico]
      apply sum_congr rfl
      intro k _
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      apply sum_congr rfl
      intro i hi
      have h := mem_range_succ_iff.mp hi
      rw [Nat.choose_symm h, mul_left_comm, Nat.choose_mul h, sq, mul_assoc]
    _ = _ := by
      rw [← sum_Ico_Ico_comm, ← range_eq_Ico]
      apply sum_congr rfl
      intro i hi
      have h := mem_range_succ_iff.mp hi
      rw [sum_Ico_eq_sum_range, show n+1-i = n-i+1 by omega]
      simp only [Nat.add_sub_cancel_left, ← mul_sum, Nat.sum_range_choose]

lemma sandwich (n : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ range (n+1), w i ^ 2) ≤ (∑ i ∈ range (n+1), w i)^2 ∧
    (∑ i ∈ range (n+1), w i)^2 ≤
      ((n : ℝ)+1) * ∑ i ∈ range (n+1), w i ^ 2 := by
  refine ⟨sum_sq_le_sq_sum_of_nonneg (fun i _ => hw i), ?_⟩
  simpa using sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun _ => (1 : ℝ)) w

lemma delannoy_bounds (n : ℕ) :
    let D := ∑ i ∈ range (n+1), (n.choose i : ℝ) * (n+i).choose i
    D ≤ ((Real.sqrt 2 + 1)^n)^2 ∧ ((Real.sqrt 2 + 1)^n)^2 ≤ ((n : ℝ)+1)*D := by
  let w (i : ℕ) : ℝ := (n.choose i : ℝ) * (n+i).choose i
  let u (i : ℕ) : ℝ := (n.choose i : ℝ) * Real.sqrt 2 ^ (n-i)
  have D : (∑ i ∈ range (n+1), w i) = ∑ i ∈ range (n+1), u i ^ 2 := by
    have e (i : ℕ) : u i ^ 2 = (n.choose i : ℝ)^2 * 2^(n-i) := by
      dsimp [u]
      rw [mul_pow, ← pow_mul, mul_comm (n-i), pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [e]
    dsimp [w]
    exact_mod_cast triangle n
  have B : (Real.sqrt 2 + 1)^n = ∑ i ∈ range (n+1), u i := by
    rw [add_comm, add_pow]
    simp [u, mul_comm]
  obtain ⟨hc,hd⟩ := sandwich n u (by intro i; dsimp [u]; positivity)
  rw [← D] at hc hd
  rw [B]
  exact ⟨hc, hd⟩

lemma bounds (n : ℕ) :
    (apery n : ℝ) ≤ ((Real.sqrt 2 + 1)^n)^4 ∧
    ((Real.sqrt 2 + 1)^n)^4 ≤ ((n : ℝ)+1)^3 * apery n := by
  let w (i : ℕ) : ℝ := (n.choose i : ℝ) * (n+i).choose i
  have A : (apery n : ℝ) = ∑ i ∈ range (n+1), w i ^ 2 := by simp [apery,w]
  obtain ⟨ha,hb⟩ := sandwich n w (by intro i; dsimp [w]; positivity)
  obtain ⟨hc,hd⟩ := delannoy_bounds n
  change (∑ i ∈ range (n+1), w i) ≤ _ at hc
  change _ ≤ ((n : ℝ)+1) * ∑ i ∈ range (n+1), w i at hd
  rw [A, show 4 = 2 * 2 by decide, pow_mul]
  constructor
  · exact ha.trans (pow_le_pow_left₀ (by dsimp [w]; positivity) hc 2)
  · refine (pow_le_pow_left₀ (by positivity) hd 2).trans ?_
    rw [mul_pow, pow_succ ((n : ℝ)+1) 2, mul_assoc]
    gcongr


theorem lengths : H1 := by
  intro n
  have hA : apery n ≠ 0 := by
    intro hz
    have h := (bounds n).2
    rw [hz, Nat.cast_zero, mul_zero] at h
    exact (not_lt.mpr h) (by positivity)
  let l := (Nat.digits 2 (apery n)).length
  have hpos : (0 : ℝ) < apery n := by positivity
  have below : (apery n : ℝ) < 2^l := by
    exact_mod_cast Nat.lt_base_pow_length_digits (b := 2) (m := apery n) (by decide)
  have above : (2 : ℝ)^l ≤ 2 * apery n := by
    dsimp [l]
    rw [Nat.length_digits 2 (apery n) (by decide) hA, pow_succ', mul_le_mul_iff_right₀ (by norm_num)]
    exact_mod_cast Nat.pow_log_le_self 2 hA
  have h₁ := Real.log_le_log hpos below.le
  have h₂ := Real.log_le_log (by positivity) above
  have h₃ := Real.log_le_log hpos (bounds n).1
  have h₄ := Real.log_le_log (by positivity) (bounds n).2
  rw [Real.log_mul (by norm_num) hpos.ne'] at h₂
  rw [Real.log_mul (by positivity) hpos.ne'] at h₄
  simp only [Real.log_pow, Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  change |(l : ℝ) * _ - _| ≤ _
  have hx := Real.log_nonneg (show (1 : ℝ) ≤ n + (1 : ℝ) by simp)
  have hy := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  rw [abs_le]
  constructor <;> linarith

lemma first_moment (g : ℕ → ℝ)
    (h : Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m, g n ^ 2) / (m : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m, g n) / (m : ℝ)^2) atTop (𝓝 0) := by
  have hsq : Tendsto (fun m : ℕ => ((∑ n ∈ Icc 1 m, g n) / (m : ℝ)^2)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun m => sq_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have e : (∑ n ∈ Icc 1 m, g n)^2 ≤ (m : ℝ) * ∑ n ∈ Icc 1 m, g n ^ 2 := by
      simpa [Nat.card_Icc] using sum_mul_sq_le_sq_mul_sq (Icc 1 m) (fun _ => (1 : ℝ)) g
    rw [div_pow]
    field_simp
    exact e
  have hs := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hs
  simpa only [Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_abs] using hs

lemma log_error : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h₀ := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, add_assoc] using h₀.comp ht

/-- In particular this settles the separate Delannoy limit from the earlier approach. -/
theorem delannoy_limit :
    Tendsto (fun n : ℕ => Real.log
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((n + k).choose k : ℝ)) / n)
      atTop (𝓝 (2 * Real.log (Real.sqrt 2 + 1))) := by
  have hc := tendsto_const_nhds (x := 2 * Real.log (Real.sqrt 2 + 1)) (f := (atTop : Filter ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hc.sub log_error) hc ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  all_goals
    let D := ∑ i ∈ range (n+1), (n.choose i : ℝ) * (n+i).choose i
    have hD : 0 < D := by
      apply sum_pos' (fun i _ => by positivity)
      exact ⟨0, by simp, by simp⟩
    obtain ⟨hu, hl⟩ := delannoy_bounds n
    have hi := Real.log_le_log hD hu
    have lo := Real.log_le_log (by positivity) hl
    rw [Real.log_mul (by positivity) hD.ne'] at lo
    simp only [Real.log_pow, Nat.cast_ofNat] at hi lo
    dsimp only [D] at hi lo
    field_simp
    linarith


lemma length_error (h : H1) :
    Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 m,
      (((Nat.digits 2 (apery n)).length : ℝ) * Real.log 2 -
        4 * (n : ℝ) * Real.log (Real.sqrt 2 + 1))) / (m : ℝ)^2) atTop (𝓝 0) := by
  have hm : Tendsto (fun m : ℕ =>
      (3 * Real.log ((m : ℝ)+1) + Real.log 2) / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (log_error.const_mul 3).add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log 2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with m hm' hpos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ)^2)]
  refine lt_of_le_of_lt ?_ hm'
  have e : (3 * Real.log ((m : ℝ)+1) + Real.log 2) / (m : ℝ) =
      (∑ _n ∈ Icc 1 m, (3 * Real.log ((m : ℝ)+1) + Real.log 2)) / (m : ℝ)^2 := by
    simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n hn
  refine (h n).trans ?_
  have hn' := (mem_Icc.mp hn).2
  gcongr

lemma indices (m : ℕ) :
    (∑ n ∈ Icc 1 m, (n : ℝ)) = m * ((m : ℝ) + 1) / 2 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379153.main := by
  intro h h₂
  have hd := first_moment (fun n => 2 * (a n : ℝ) - (Nat.digits 2 (apery n)).length) h₂
  let c := Real.log (Real.sqrt 2 + 1) / Real.log 2
  have ht : Tendsto (fun m : ℕ => c * (1 + 1 / (m : ℝ))) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)).const_mul c
  have hlim := (ht.add (hd.div_const 2)).add ((length_error h).div_const (2 * Real.log 2))
  simp only [zero_div, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have ht2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  dsimp only [c]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, indices]
  field_simp
  ring

end OMA.R_oeis_a379153_R2

