import OMAReductions.R_RegularPrimes_regularprime_conjecture_R3_H2_R1

-- Step RegularPrimes.regularprime_conjecture.R3.H2.R1.H1
-- Reduction by @kumagi. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- For even k >= 2, B_k is nonzero (Euler's formula for zeta(k) gives a positive sum),
-- |B_k| <= k!/(3*2^k) (compare zeta(k) with zeta(2) = pi^2/6), and (k+1)! * B_k is an
-- integer by von Staudt-Clausen, so |num B_k| <= (k+1)! * k! / (3*2^k) <= (k+1)^(2k).

namespace OMA.RegularPrimesH1Proof

open Real Finset


lemma rp_fact_mul_bernoulli_int (k : ℕ) :
    ∃ z : ℤ, ((2 * k + 1).factorial : ℚ) * bernoulli (2 * k) = z := by
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
  obtain ⟨w, hw⟩ : ∃ w : ℤ, ((2 * k + 1).factorial : ℚ) *
      (∑ p ∈ range (2 * k + 2) with p.Prime ∧ (p - 1) ∣ 2 * k, (1 : ℚ) / p) = w := by
    refine ⟨∑ p ∈ range (2 * k + 2) with p.Prime ∧ (p - 1) ∣ 2 * k,
      (((2 * k + 1).factorial / p : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rw [Int.cast_natCast, Nat.cast_div (Nat.dvd_factorial hp.2.1.pos (by omega))
      (by exact_mod_cast hp.2.1.ne_zero)]
    ring
  refine ⟨(2 * k + 1).factorial * T - w, ?_⟩
  push_cast
  rw [hT, mul_add, hw]
  ring

lemma rp_bern_bounds (j : ℕ) (hj : j ≠ 0) :
    bernoulli (2 * j) ≠ 0 ∧
      |((bernoulli (2 * j) : ℚ) : ℝ)| * (3 * 4 ^ j) ≤ ((2 * j).factorial : ℝ) := by
  have hs := hasSum_zeta_nat hj
  have hnn : ∀ n : ℕ, 0 ≤ 1 / (n : ℝ) ^ (2 * j) := fun n => by positivity
  have h1 := le_hasSum hs 1 (fun n _ => hnn n)
  simp only [Nat.cast_one, one_pow, div_one] at h1
  have h2 := hasSum_le (fun n => ?_) hs hasSum_zeta_two
  rotate_left
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hj]
    · apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  set B : ℝ := ((bernoulli (2 * j) : ℚ) : ℝ) with hB
  have hF : (0 : ℝ) < (2 * j).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpi : π ^ 2 ≤ π ^ (2 * j) := pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by omega)
  have h4 : (2 : ℝ) ^ (2 * j - 1) * 2 = 4 ^ j := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]; norm_num
  have habs : |(-1 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) * B / ((2 * j).factorial : ℝ)|
      = (2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) * |B| / ((2 * j).factorial : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2 ^ (2 * j - 1)),
      abs_of_pos (by positivity : (0:ℝ) < π ^ (2 * j)), abs_of_pos hF]
  constructor
  · intro h0
    have : B = 0 := by rw [hB, h0]; simp
    rw [this] at h1
    simp at h1
    linarith
  · have hle : (2 : ℝ) ^ (2 * j - 1) * π ^ (2 * j) * |B| / ((2 * j).factorial : ℝ) ≤ π ^ 2 / 6 := by
      rw [← habs, abs_of_pos (by linarith)]
      exact h2
    rw [div_le_iff₀ hF] at hle
    have hB0 : 0 ≤ |B| := abs_nonneg B
    have hpi2 : 0 < π ^ 2 := by positivity
    have h2p : (0:ℝ) < 2 ^ (2 * j - 1) := by positivity
    have key : (2 : ℝ) ^ (2 * j - 1) * π ^ 2 * |B| ≤ π ^ 2 / 6 * ((2 * j).factorial : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi h2p.le) hB0).trans hle
    have key2 : (2 : ℝ) ^ (2 * j - 1) * |B| * 6 ≤ ((2 * j).factorial : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hpi2
      linarith [key]
    calc |B| * (3 * 4 ^ j) = (2 : ℝ) ^ (2 * j - 1) * |B| * 6 := by rw [← h4]; ring
      _ ≤ _ := key2

lemma rp_lin_le_pow (j : ℕ) : 2 * j + 1 ≤ 3 * 4 ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma rp_nat_bound (j : ℕ) :
    (2 * j + 1).factorial * (2 * j).factorial ≤ 3 * 4 ^ j * (2 * j + 1) ^ (2 * (2 * j)) := by
  have h1 : (2 * j + 1).factorial ≤ (2 * j + 1) ^ (2 * j + 1) := Nat.factorial_le_pow _
  have h2 : (2 * j).factorial ≤ (2 * j + 1) ^ (2 * j) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have h3 : 2 * j + 1 ≤ 3 * 4 ^ j := rp_lin_le_pow j
  calc (2 * j + 1).factorial * (2 * j).factorial
      ≤ (2 * j + 1) ^ (2 * j + 1) * (2 * j + 1) ^ (2 * j) := Nat.mul_le_mul h1 h2
    _ = (2 * j + 1) * (2 * j + 1) ^ (2 * (2 * j)) := by ring
    _ ≤ 3 * 4 ^ j * (2 * j + 1) ^ (2 * (2 * j)) := Nat.mul_le_mul_right _ h3

theorem rp_H1' : ∀ k : ℕ, 2 ≤ k → Even k →
    0 < (bernoulli' k).num.natAbs ∧ (bernoulli' k).num.natAbs ≤ (k+1)^(2*k) := by
  intro k hk hev
  obtain ⟨j, rfl⟩ := hev
  rw [← two_mul] at *
  have hj : j ≠ 0 := by omega
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  obtain ⟨hne, hbd⟩ := rp_bern_bounds j hj
  obtain ⟨z, hz⟩ := rp_fact_mul_bernoulli_int j
  have hN : ((2 * j + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hBz : bernoulli (2 * j) = Rat.divInt z ((2 * j + 1).factorial : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [← hz, mul_div_cancel_left₀ _ hN]
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hne
    have : ((2 * j + 1).factorial : ℚ) * bernoulli (2 * j) = 0 := by rw [hz]; simp
    exact (mul_eq_zero.mp this).resolve_left hN
  have hdvd : (bernoulli (2 * j)).num ∣ z := by
    rw [hBz]; exact Rat.num_dvd z (by exact_mod_cast (Nat.factorial_pos _).ne')
  have hle : (bernoulli (2 * j)).num.natAbs ≤ z.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) (Int.natAbs_dvd_natAbs.mpr hdvd)
  -- bound |z|
  have hzR : (z.natAbs : ℝ) * (3 * 4 ^ j) ≤ ((2 * j + 1).factorial : ℝ) * (2 * j).factorial := by
    have hzq : ((z : ℚ) : ℝ) = ((2 * j + 1).factorial : ℝ) * ((bernoulli (2 * j) : ℚ) : ℝ) := by
      rw [← hz]; push_cast; ring
    have habs : (z.natAbs : ℝ) = |((z : ℚ) : ℝ)| := by
      rw [Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [habs, hzq, abs_mul, abs_of_pos (by exact_mod_cast Nat.factorial_pos _ : (0:ℝ) < _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)
  have hzN : z.natAbs * (3 * 4 ^ j) ≤ (2 * j + 1).factorial * (2 * j).factorial := by
    exact_mod_cast hzR
  refine ⟨Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hne), hle.trans ?_⟩
  have := (hzN.trans (rp_nat_bound j))
  rw [mul_comm (3 * 4 ^ j)] at this
  exact Nat.le_of_mul_le_mul_right this (by positivity)

end OMA.RegularPrimesH1Proof

theorem OMA.solution : OMA.R_RegularPrimes_regularprime_conjecture_R3_H2_R1.H1 :=
  OMA.RegularPrimesH1Proof.rp_H1'
