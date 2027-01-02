import OMAStatements.S_arxiv_2012_00610_c2
import Mathlib

/-!
Disproof of the conjecture of arXiv:2012.00610 on `π((x+1)²) - π(x²)`: the upper bound fails for
arbitrarily large `x`.

Suppose the upper bound holds for all `x ≥ x₀`. Every prime `p > x²` has `log p / p ≤ 2 log x / x²`,
so summing over `x` bounds `S(N²) = ∑_{p ≤ N²} log p / p` from above by
`2 log N - ½ log log N + O(1)`. The term `½ log log N` comes from the difference between
`½ x² / log x` and the logarithmic integral. But Legendre's formula for `N!` gives
`S(n) ≥ log n - O(1)` (the lower half of Mertens' first theorem), a contradiction. The lower bound of
the conjecture is not addressed.
-/

namespace SquareGaps

open OMA.S_arxiv_2012_00610_c2

/-- `∑_{p ≤ n} log p / p`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, Real.log p / p

/-- The convergent sum `∑ 1 / x^(3/2)`. -/
noncomputable def R : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)

theorem sum_le_R (s : Finset ℕ) : ∑ n ∈ s, (n : ℝ) ^ (-(3 / 2) : ℝ) ≤ R :=
  (Real.summable_nat_rpow.2 (by norm_num)).sum_le_tsum s fun _ _ => by positivity

theorem half_div (x : ℝ) (hx : 0 < x) : x ^ (1 / 2 : ℝ) / x ^ 2 = x ^ (-(3 / 2) : ℝ) := by
  rw [← Real.rpow_two, ← Real.rpow_sub hx]
  norm_num

theorem log_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Real.log u - Real.log v ≤ (u - v) / v := by
  rw [← Real.log_div hu.ne' hv.ne', sub_div, div_self hv.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu hv)

/-! ### The lower half of Mertens' first theorem -/

theorem mertens_lower (n : ℕ) (hn : 1 ≤ n) : Real.log n - (1 + 4 * R) ≤ S n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) * (Real.log n - 1) ≤
      n * ∑ p ∈ n.primesLE, (Real.log p / p + 4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
    have s := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp _ hn'.le n)
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow] at s
    refine (show _ ≤ Real.log n.factorial by linarith).trans ?_
    rw [Real.log_nat_eq_sum_factorization, Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := n.primesLE) (fun p hp =>
      Nat.mem_primesLE.2 ⟨not_lt.1 fun h => Finsupp.mem_support_iff.1 hp
        (Nat.factorization_factorial_eq_zero_of_lt h), Nat.prime_of_mem_primeFactors hp⟩)
      fun p _ _ => by positivity).trans (Finset.sum_le_sum fun p hp => ?_)
    have pp := Nat.prime_of_mem_primesLE hp
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
    have p0 : (0 : ℝ) < p := by linarith
    have b1 : 1 / ((p : ℝ) - 1) ≤ 1 / p + 2 / (p : ℝ) ^ 2 := by
      rw [div_add_div _ _ p0.ne' (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left p2 p0.le]
    have b2 : Real.log p / (p : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
      have := Real.log_le_rpow_div p0.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← half_div p p0, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have b3 : (n.factorial.factorization p : ℝ) ≤ n * (1 / ((p : ℝ) - 1)) := by
      refine (Nat.cast_le.2 (Nat.factorization_factorial_le_div_pred pp n)).trans
        (Nat.cast_div_le.trans_eq ?_)
      rw [Nat.cast_pred pp.pos, mul_one_div]
    refine (mul_le_mul_of_nonneg_right b3 (Real.log_natCast_nonneg p)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hn'.le
    have := mul_le_mul_of_nonneg_right b1 (Real.log_natCast_nonneg p)
    ring_nf at this b2 ⊢
    linarith
  replace h := le_of_mul_le_mul_left h hn'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold S
  linarith [sum_le_R n.primesLE]

/-! ### Blocks between consecutive squares -/

theorem S_block (n m : ℕ) (hn : 3 ≤ n) (hm : n ≤ m) :
    S m - S n ≤ ((m.primeCounting : ℝ) - n.primeCounting) * (Real.log n / n) := by
  have hs := Nat.primesLE_mono hm
  simp only [S, ← Nat.primesLE_card_eq_primeCounting]
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right, ← Finset.cast_card_sdiff hs, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
  have hnp : (n : ℝ) ≤ p := by
    exact_mod_cast (not_lt.1 fun h => hp.2 ⟨h.le, hp.1.2⟩ : n ≤ p)
  have he : Real.exp 1 ≤ n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  exact Real.log_div_self_antitoneOn he (he.trans hnp) hnp

/-- The comparison function. -/
noncomputable def phi (x : ℕ) : ℝ :=
  2 * Real.log ((x : ℝ) - 1) - 1 / 2 * Real.log (Real.log x)

theorem block_le (x : ℕ) (hx : 3 ≤ x)
    (h : (Nat.primeCounting ((x + 1) ^ 2) : ℤ) - (Nat.primeCounting (x ^ 2) : ℤ) ≤
      ⌊mainTerm x + Real.log x ^ 2 * Real.log (Real.log x)⌋) :
    S ((x + 1) ^ 2) - S (x ^ 2) ≤ phi (x + 1) - phi x + 8193 * (x : ℝ) ^ (-(3 / 2) : ℝ) := by
  have h1 := Int.le_floor.1 h
  have h2 := S_block (x ^ 2) ((x + 1) ^ 2) (by nlinarith) (by nlinarith)
  have x3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  push_cast [mainTerm, Real.log_pow] at h1 h2
  unfold phi
  rw [Nat.cast_add_one, add_sub_cancel_right, ← half_div x (by linarith)]
  generalize (x : ℝ) = y at *
  have y0 : 0 < y := by linarith
  have u0 : 0 < y + 1 := by linarith
  have a1 : 1 < Real.log y := by
    rw [Real.lt_log_iff_exp_lt y0]
    linarith [Real.exp_one_lt_d9]
  have a0 : 0 < Real.log y := by linarith
  have b0 : 0 < Real.log (y + 1) := Real.log_pos (by linarith)
  have hd1 := log_sub y0 u0
  have hd2 := log_sub u0 y0
  have h3 := log_sub (by linarith : 0 < y - 1) y0
  have h4 := log_sub b0 a0
  have h5 := Real.log_le_self a0.le
  have h6 := pow_le_pow_left₀ a0.le (Real.log_le_rpow_div y0.le (by norm_num : (0 : ℝ) < 1 / 8)) 4
  rw [div_pow, ← Real.rpow_mul_natCast y0.le, show (1 / 8 : ℝ) * (4 : ℕ) = 1 / 2 by norm_num] at h6
  have s1 := Real.one_le_rpow (by linarith : 1 ≤ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  generalize y ^ (1 / 2 : ℝ) = s at *
  generalize Real.log (y + 1) = b at *
  generalize Real.log (y - 1) = c at *
  generalize Real.log y = a at *
  rw [show s / (1 / 8) ^ 4 = 4096 * s by ring] at h6
  have k1 : 1 ≤ (b - a) * (y + 1) := by
    rw [← div_le_iff₀ u0]
    have : (y - (y + 1)) / (y + 1) = -(1 / (y + 1)) := by ring
    linarith
  have hd : b ≤ a + 1 / y := by
    have : (y + 1 - y) / y = 1 / y := by ring
    linarith
  have k2 : (y - 1) * b ≤ (y + 1) * a := by
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ y - 1 by linarith)
    have : (y - 1) * (1 / y) ≤ 1 := by
      rw [mul_one_div, div_le_one y0]
      linarith
    nlinarith
  have key : (y + 1) ^ 2 * a / b ≤ (y + 1) ^ 2 - (y - 1) / a := by
    rw [le_sub_iff_add_le, div_add_div _ _ b0.ne' a0.ne', div_le_iff₀ (mul_pos b0 a0)]
    nlinarith [mul_le_mul_of_nonneg_left k1 (mul_nonneg u0.le a0.le)]
  refine h2.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
  have e : (1 / 2 * ((y + 1) ^ 2 / b - y ^ 2 / a) + a ^ 2 * Real.log a) * (2 * a / y ^ 2) =
      ((y + 1) ^ 2 * a / b - y ^ 2 + 2 * (a ^ 3 * Real.log a)) / y ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h7 : Real.log b - Real.log a ≤ 1 / y / a :=
    h4.trans (div_le_div_of_nonneg_right (by linarith) a0.le)
  have e1 := mul_le_mul_of_nonneg_left h5 (pow_nonneg a0.le 3)
  have h8 : 1 / y ≤ a - c := by
    have : (y - 1 - y) / y = -(1 / y) := by ring
    linarith
  have e2 := mul_le_mul_of_nonneg_right
    (show 2 * (1 / y) - 1 / 2 * (1 / y / a) ≤ 2 * (a - c) - 1 / 2 * (Real.log b - Real.log a) by
      linarith) (sq_nonneg y)
  have e3 : (2 * (1 / y) - 1 / 2 * (1 / y / a)) * y ^ 2 = 2 * y - y / a / 2 := by
    field_simp
  have e4 : 8193 * (s / y ^ 2) * y ^ 2 = 8193 * s := by field_simp
  have e5 : y / a / 2 ≤ (y - 1) / a := by
    rw [div_div, div_le_div_iff₀ (by positivity) a0]
    nlinarith [mul_le_mul_of_nonneg_left x3 a0.le]
  nlinarith

end SquareGaps

open Filter SquareGaps in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_00610_c2.main) := by
  intro hmain
  obtain ⟨x0, hx⟩ := eventually_atTop.1 (hmain.and (eventually_ge_atTop 3))
  have ht : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, h1, hN⟩ := ((ht.eventually_gt_atTop (2 * (S (x0 ^ 2) - phi x0 + 8197 * R + 1))).and
    (eventually_ge_atTop x0)).exists
  have h2 := Finset.sum_le_sum (s := Finset.Ico x0 N) fun x hx' =>
    have h := hx x (Finset.mem_Ico.1 hx').1
    block_le x h.2 h.1.2
  rw [Finset.sum_add_distrib, Finset.sum_Ico_sub (fun x => S (x ^ 2)) hN, Finset.sum_Ico_sub phi hN,
    ← Finset.mul_sum] at h2
  have N3 := (hx N hN).2
  have h3 := mertens_lower (N ^ 2) (Nat.one_le_pow _ _ (by omega))
  norm_num [Real.log_pow] at h3
  have h4 : Real.log ((N : ℝ) - 1) ≤ Real.log N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast N3
    exact Real.log_le_log (by linarith) (by linarith)
  unfold phi at h1 h2
  linarith [sum_le_R (Finset.Ico x0 N)]
