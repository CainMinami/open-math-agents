import OMAReductions.R_oeis_a005115_R2
import Mathlib

/-!
Proof of oeis-a005115.R2.H1: Euler product and primorial bound for n >= 28.

Structure:
1. Elementary Real.log inequalities, Machin-like bounds for small primes, and Stirling bounds.
2. Fast certified prime list up to 1000 and Chebyshev-30 primorial bound primorial m * 5^m <= 16^m.
3. Legendre upper and lower bounds for S(m) = sum_{p <= m} log(p)/p.
4. Discrete Abel summation and 6k +- 1 quadratic tail bound for products over primes in (M, Y].
5. Purely analytic proof for n >= 200 (Part A).
6. Hybrid proof for 28 <= n <= 199 using M = 1000 and kernel verification (Part B).
-/

-- Step oeis-a005115.R2.H1: hypothesis H1 of reduction oeis-a005115.R2
-- Credit: @fullstackzach

namespace OMA.OeisA005115R2H1

open Finset

/-! Section 1: Elementary Real.log and Stirling bounds -/

private lemma log_ratio_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (2 * t ^ 2 / ((1 + t) * (1 - t))) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h2.ne'
    have hl := hq.log (div_pos h1 h2).ne'
    have h2t : HasDerivAt (fun x => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hsub : HasDerivAt f
        (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t)) - 2) t :=
      hl.sub h2t
    refine hsub.congr_deriv ?_
    field_simp [h1.ne', h2.ne']
    ring
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
      have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
      have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
      positivity
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  linarith

private lemma log_ratio_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + (2 / 3) * u ^ 3 / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun t => 2 * t + (2 / 3) * t ^ 3 / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g ((4 / 3) * t ^ 4 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have h2 : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have h12 : (0 : ℝ) < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun x => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hd2num : HasDerivAt (fun x => (2 / 3 : ℝ) * x ^ 3) (2 * t ^ 2) t := by
      refine ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv ?_
      norm_num; ring
    have hd2den : HasDerivAt (fun x => 1 - x ^ 2) (-2 * t) t := by
      refine ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv ?_
      norm_num
    have hd2 := hd2num.div hd2den h12.ne'
    have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h2.ne'
    have hl := hq.log (div_pos h1 h2).ne'
    refine ((hd1.add hd2).sub hl).congr_deriv ?_
    field_simp [h1.ne', h2.ne', h12.ne']
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
      positivity
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma neg_log_one_sub_le {x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc1 : c < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - c)) := by
  let g : ℝ → ℝ := fun t => t + t ^ 2 / (2 * (1 - c)) + Real.log (1 - t)
  have h1c : 0 < 1 - c := by linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) c,
      HasDerivAt g (t * (1 / (1 - c) - 1 / (1 - t))) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2, hc1]
    have hd1 : HasDerivAt (fun s => s) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun s => s ^ 2 / (2 * (1 - c))) (t / (1 - c)) t := by
      refine ((hasDerivAt_pow 2 t).div_const (2 * (1 - c))).congr_deriv ?_
      norm_num; field_simp [h1c.ne']
    have hd3 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hsub.log h1t.ne'
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    field_simp [h1c.ne', h1t.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have hle : 1 / (1 - t) ≤ 1 / (1 - c) :=
        one_div_le_one_div_of_le h1c (by linarith [ht.2])
      exact mul_nonneg ht.1.le (sub_nonneg.mpr hle)
  have hle := hmono ⟨le_rfl, hx0.trans hxc⟩ ⟨hx0, hxc⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma log_div_bounds {p q : ℝ} (hq : 0 < q) (hpq : q < p) :
    2 * ((p - q) / (p + q)) ≤ Real.log (p / q) ∧
      Real.log (p / q) ≤
        2 * ((p - q) / (p + q)) +
          (2 / 3) * ((p - q) / (p + q)) ^ 3 / (1 - ((p - q) / (p + q)) ^ 2) := by
  set u := (p - q) / (p + q)
  have hpq_pos : 0 < p + q := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hpq_pos.le
  have hu1 : u < 1 := by
    rw [div_lt_one hpq_pos]
    linarith
  have hrat : (1 + u) / (1 - u) = p / q := by
    have h1 : 1 + u = 2 * p / (p + q) := by
      dsimp [u]
      field_simp [hpq_pos.ne']
      ring
    have h2 : 1 - u = 2 * q / (p + q) := by
      dsimp [u]
      field_simp [hpq_pos.ne']
      ring
    rw [h1, h2]
    field_simp [hpq_pos.ne', hq.ne']
  rw [← hrat]
  exact ⟨log_ratio_ge hu0 hu1, log_ratio_le hu0 hu1⟩

private lemma log_16_15_bounds :
    (645161 / 10000000 : ℝ) ≤ Real.log (16 / 15) ∧ Real.log (16 / 15) ≤ 645386 / 10000000 := by
  have h := log_div_bounds (p := (16 : ℝ)) (q := 15) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma log_25_24_bounds :
    (408163 / 10000000 : ℝ) ≤ Real.log (25 / 24) ∧ Real.log (25 / 24) ≤ 408220 / 10000000 := by
  have h := log_div_bounds (p := (25 : ℝ)) (q := 24) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma log_81_80_bounds :
    (124223 / 10000000 : ℝ) ≤ Real.log (81 / 80) ∧ Real.log (81 / 80) ≤ 124226 / 10000000 := by
  have h := log_div_bounds (p := (81 : ℝ)) (q := 80) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma log_two_bounds :
    (69296 / 100000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 69315 / 100000 := by
  have h2 : (2 : ℝ) = (16 / 15) ^ 7 * (25 / 24) ^ 5 * (81 / 80) ^ 3 := by norm_num
  have hl : Real.log 2 = 7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
    conv_lhs => rw [h2]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨h1l, h1u⟩ := log_16_15_bounds
  obtain ⟨h2l, h2u⟩ := log_25_24_bounds
  obtain ⟨h3l, h3u⟩ := log_81_80_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_three_bounds :
    (109831 / 100000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109862 / 100000 := by
  have h3 : (3 : ℝ) = (16 / 15) ^ 11 * (25 / 24) ^ 8 * (81 / 80) ^ 5 := by norm_num
  have hl : Real.log 3 = 11 * Real.log (16 / 15) + 8 * Real.log (25 / 24) + 5 * Real.log (81 / 80) := by
    conv_lhs => rw [h3]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨h1l, h1u⟩ := log_16_15_bounds
  obtain ⟨h2l, h2u⟩ := log_25_24_bounds
  obtain ⟨h3l, h3u⟩ := log_81_80_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_five_bounds :
    (160900 / 100000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160945 / 100000 := by
  have h5 : (5 : ℝ) = (16 / 15) ^ 16 * (25 / 24) ^ 12 * (81 / 80) ^ 7 := by norm_num
  have hl : Real.log 5 = 16 * Real.log (16 / 15) + 12 * Real.log (25 / 24) + 7 * Real.log (81 / 80) := by
    conv_lhs => rw [h5]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨h1l, h1u⟩ := log_16_15_bounds
  obtain ⟨h2l, h2u⟩ := log_25_24_bounds
  obtain ⟨h3l, h3u⟩ := log_81_80_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_8_7_bounds :
    (133333 / 1000000 : ℝ) ≤ Real.log (8 / 7) ∧ Real.log (8 / 7) ≤ 133532 / 1000000 := by
  have h := log_div_bounds (p := (8 : ℝ)) (q := 7) (by norm_num) (by norm_num)
  constructor <;> linarith

private lemma log_seven_bounds :
    (194534 / 100000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 194612 / 100000 := by
  have h7 : (7 : ℝ) = 2 ^ 3 / (8 / 7) := by norm_num
  have hl : Real.log 7 = 3 * Real.log 2 - Real.log (8 / 7) := by
    conv_lhs => rw [h7]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    norm_num
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  obtain ⟨h87l, h87u⟩ := log_8_7_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_eleven_bounds :
    (239721 / 100000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 239797 / 100000 := by
  obtain ⟨h1211l, h1211u⟩ := log_div_bounds (p := (12 : ℝ)) (q := 11) (by norm_num) (by norm_num)
  have h11 : (11 : ℝ) = 2 ^ 2 * 3 / (12 / 11) := by norm_num
  have hl : Real.log 11 = 2 * Real.log 2 + Real.log 3 - Real.log (12 / 11) := by
    conv_lhs => rw [h11]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_thirteen_bounds :
    (256423 / 100000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 256497 / 100000 := by
  obtain ⟨h1312l, h1312u⟩ := log_div_bounds (p := (13 : ℝ)) (q := 12) (by norm_num) (by norm_num)
  have h13 : (13 : ℝ) = 2 ^ 2 * 3 * (13 / 12) := by norm_num
  have hl : Real.log 13 = 2 * Real.log 2 + Real.log 3 + Real.log (13 / 12) := by
    conv_lhs => rw [h13]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    norm_num
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_16_5_bounds :
    (116282 / 100000 : ℝ) ≤ Real.log (16 / 5) ∧ Real.log (16 / 5) ≤ 116316 / 100000 := by
  have h : (16 / 5 : ℝ) = 3 * (16 / 15) := by norm_num
  have hl : Real.log (16 / 5) = Real.log 3 + Real.log (16 / 15) := by
    rw [h, Real.log_mul (by positivity) (by positivity)]
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  obtain ⟨h1615l, h1615u⟩ := log_16_15_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_1000_bounds :
    (69059 / 10000 : ℝ) ≤ Real.log 1000 ∧ Real.log 1000 ≤ 69078 / 10000 := by
  have h : (1000 : ℝ) = (16 / 15) ^ 69 * (25 / 24) ^ 51 * (81 / 80) ^ 30 := by norm_num
  have hl : Real.log 1000 =
      69 * Real.log (16 / 15) + 51 * Real.log (25 / 24) + 30 * Real.log (81 / 80) := by
    conv_lhs => rw [h]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨h1l, h1u⟩ := log_16_15_bounds
  obtain ⟨h2l, h2u⟩ := log_25_24_bounds
  obtain ⟨h3l, h3u⟩ := log_81_80_bounds
  rw [hl]
  constructor <;> linarith

private lemma log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : x = (Real.sqrt x / 2) ^ 2 * 4 := by
    have : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    ring_nf
    linarith
  have hl : Real.log x = 2 * Real.log (Real.sqrt x / 2) + 2 * Real.log 2 := by
    conv_lhs => rw [hsq]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hle := Real.log_le_sub_one_of_pos (div_pos hs (by norm_num : (0 : ℝ) < 2))
  have h2 := log_two_bounds.2
  linarith

private lemma log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log n - n + 11 / 12 ≤ Real.log (n.factorial) := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) + 1 / 2) * Real.log m - m + 1 / (12 * (m : ℝ)) + 11 / 12 ≤
        Real.log (m.factorial) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp
      norm_num
    | succ j hj ihj =>
      have hj_pos : (0 : ℝ) < j := by positivity
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      set u : ℝ := 1 / (2 * (j : ℝ) + 1)
      have h2j1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u < 1 := by
        rw [div_lt_one h2j1]
        linarith
      have hrat : (1 + u) / (1 - u) = ((j : ℝ) + 1) / (j : ℝ) := by
        dsimp [u]
        field_simp [h2j1.ne', hj_pos.ne']
        ring
      have hlog := log_ratio_le hu0 hu1
      rw [hrat, Real.log_div hj1_pos.ne' hj_pos.ne'] at hlog
      have hstep : ((j : ℝ) + 1 / 2) * (Real.log ((j : ℝ) + 1) - Real.log j) ≤
          1 + 1 / (12 * (j : ℝ) * ((j : ℝ) + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (j : ℝ) + 1 / 2)
        have hsimp : ((j : ℝ) + 1 / 2) * (2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2)) =
            1 + 1 / (12 * (j : ℝ) * ((j : ℝ) + 1)) := by
          have h1u_eq : 1 - u ^ 2 = 4 * (j : ℝ) * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2 := by
            dsimp [u]
            field_simp [h2j1.ne']
            ring
          rw [h1u_eq]
          dsimp [u]
          field_simp [h2j1.ne', hj_pos.ne', hj1_pos.ne']
          ring
        linarith
      have hfac : Real.log ((j + 1).factorial : ℝ) =
          Real.log ((j : ℝ) + 1) + Real.log (j.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        push_cast
        rfl
      have hdiff : 1 / (12 * (j : ℝ)) - 1 / (12 * ((j : ℝ) + 1)) =
          1 / (12 * (j : ℝ) * ((j : ℝ) + 1)) := by
        field_simp [hj_pos.ne', hj1_pos.ne']
        ring
      push_cast
      rw [hfac]
      linarith
  have h := hstrong n hn
  have hpos : (0 : ℝ) < 1 / (12 * (n : ℝ)) := by positivity
  linarith

private lemma log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ ((n : ℝ) + 1 / 2) * Real.log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set u : ℝ := 1 / (2 * (k : ℝ) + 1)
    have h2k1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      rw [div_lt_one h2k1]
      linarith
    have hrat : (1 + u) / (1 - u) = ((k : ℝ) + 1) / (k : ℝ) := by
      dsimp [u]
      field_simp [h2k1.ne', hk_pos.ne']
      ring
    have hlog := log_ratio_ge hu0 hu1
    rw [hrat, Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hstep : 1 ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log k) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ (k : ℝ) + 1 / 2)
      have hsimp : ((k : ℝ) + 1 / 2) * (2 * u) = 1 := by
        dsimp [u]
        field_simp [h2k1.ne']
        try ring
      linarith
    have hfac : Real.log ((k + 1).factorial : ℝ) =
        Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast
      rfl
    push_cast
    rw [hfac]
    linarith

private lemma stirling_lower_aux_mono :
    MonotoneOn (fun x : ℝ => (x - 1 / 2) * Real.log x - x) (Set.Ici 2) := by
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ),
      HasDerivAt (fun x : ℝ => (x - 1 / 2) * Real.log x - x) (Real.log t - 1 / (2 * t)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun x => x - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hsub := (hd1.mul hd2).sub (hasDerivAt_id t)
    refine hsub.congr_deriv ?_
    field_simp [ht0.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
  · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hderiv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht2 : (2 : ℝ) < t := Set.mem_Ioi.mp ht
    rw [(hderiv t (Set.mem_Ici.mpr ht2.le)).deriv]
    have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2.le
    have h2 := log_two_bounds.1
    have hinv : 1 / (2 * t) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by linarith) (by norm_num)]
      linarith
    linarith

private lemma log_factorial_lower_sub_one (k : ℕ) (x : ℝ) (hx2 : 2 ≤ x) (hxk : x ≤ (k : ℝ) + 1) :
    (x - 1 / 2) * Real.log x - x + 11 / 12 ≤ Real.log (k.factorial) := by
  have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hst := log_factorial_lower (k + 1) hk1
  have hfac : Real.log ((k + 1).factorial : ℝ) =
      Real.log ((k : ℝ) + 1) + Real.log (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    rfl
  rw [hfac] at hst
  push_cast at hst
  have hmono := stirling_lower_aux_mono hx2 (hx2.trans hxk) hxk
  linarith

private lemma stirling_upper_aux_mono :
    MonotoneOn (fun x : ℝ => (x + 1 / 2) * Real.log x - x) (Set.Ici 1) := by
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun x : ℝ => (x + 1 / 2) * Real.log x - x) (Real.log t + 1 / (2 * t)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun x => x + 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).add_const (1 / 2 : ℝ)
    have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hsub := (hd1.mul hd2).sub (hasDerivAt_id t)
    refine hsub.congr_deriv ?_
    field_simp [ht0.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hderiv t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    rw [(hderiv t (Set.mem_Ici.mpr ht1.le)).deriv]
    have h1 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have h2 : 0 < 1 / (2 * t) := by positivity
    linarith

private lemma log_factorial_upper_real (k : ℕ) (x : ℝ) (hx1 : 1 ≤ x) (hkx : (k : ℝ) ≤ x) :
    Real.log (k.factorial) ≤ (x + 1 / 2) * Real.log x - x + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hmono := stirling_upper_aux_mono (le_rfl : (1 : ℝ) ≤ 1) hx1 hx1
    simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one] at hmono ⊢
    linarith
  · have hst := log_factorial_upper k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hmono := stirling_upper_aux_mono hk1 hx1 hkx
    linarith

/-! Section 2: Certified prime list up to 1000 and Chebyshev-30 primorial bound -/

private def primes1000PA : List (ℕ × ℕ) := [
  (2, 100), (3, 158), (5, 232), (7, 280), (11, 345), (13, 370), (17, 408), (19, 424),
  (23, 452), (29, 485), (31, 495), (37, 520), (41, 535), (43, 542), (47, 555), (53, 572),
  (59, 588), (61, 593), (67, 606), (71, 614), (73, 618), (79, 630), (83, 637), (89, 647),
  (97, 659), (101, 665), (103, 668), (107, 674), (109, 676), (113, 682), (127, 698), (131, 703),
  (137, 709), (139, 711), (149, 721), (151, 723), (157, 729), (163, 734), (167, 738), (173, 743),
  (179, 748), (181, 749), (191, 757), (193, 759), (197, 762), (199, 763), (211, 772), (223, 780),
  (227, 782), (229, 783), (233, 786), (239, 790), (241, 791), (251, 797), (257, 800), (263, 803),
  (269, 807), (271, 808), (277, 811), (281, 813), (283, 814), (293, 819), (307, 826), (311, 828),
  (313, 829), (317, 830), (331, 837), (337, 839), (347, 843), (349, 844), (353, 846), (359, 848),
  (367, 851), (373, 854), (379, 856), (383, 858), (389, 860), (397, 863), (401, 864), (409, 867),
  (419, 871), (421, 871), (431, 875), (433, 875), (439, 877), (443, 879), (449, 881), (457, 883),
  (461, 884), (463, 885), (467, 886), (479, 890), (487, 892), (491, 893), (499, 896), (503, 897),
  (509, 899), (521, 902), (523, 903), (541, 907), (547, 909), (557, 912), (563, 913), (569, 915),
  (571, 915), (577, 917), (587, 919), (593, 921), (599, 922), (601, 923), (607, 924), (613, 925),
  (617, 926), (619, 927), (631, 930), (641, 932), (643, 932), (647, 933), (653, 935), (659, 936),
  (661, 936), (673, 939), (677, 940), (683, 941), (691, 943), (701, 945), (709, 946), (719, 948),
  (727, 950), (733, 951), (739, 952), (743, 953), (751, 955), (757, 956), (761, 957), (769, 958),
  (773, 959), (787, 962), (797, 963), (809, 965), (811, 966), (821, 968), (823, 968), (827, 969),
  (829, 969), (839, 971), (853, 973), (857, 974), (859, 974), (863, 975), (877, 977), (881, 978),
  (883, 978), (887, 979), (907, 982), (911, 983), (919, 984), (929, 985), (937, 987), (941, 987),
  (947, 988), (953, 989), (967, 991), (971, 992), (977, 993), (983, 994), (991, 995), (997, 996)
]

private def primes1000 : List ℕ := primes1000PA.map Prod.fst

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 35

private lemma isPrimeFast_loop_eq_true_iff (n d fuel : ℕ) (hfuel : n < (d + fuel) * (d + fuel)) :
    isPrimeFast.loop n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeFast.loop, add_zero] at hfuel ⊢
    constructor
    · intro _ k hdk hkn
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro _; trivial
  | succ f ih =>
    unfold isPrimeFast.loop
    split_ifs with h1 h2
    · constructor
      · intro _ k hdk hkn
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · intro _; trivial
    · simp only [false_iff]
      intro hall
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      exact hall d le_rfl (by omega) hdvd
    · have hfuel' : n < (d + 1 + f) * (d + 1 + f) := by
        have : d + 1 + f = d + (f + 1) := by omega
        rw [this]; exact hfuel
      rw [ih (d + 1) hfuel']
      constructor
      · intro hall k hdk hkn hdvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact h2 (beq_iff_eq.mpr this)
        · exact hall k hlt hkn hdvd
      · intro hall k hdk hkn
        exact hall k (by omega) hkn

private lemma isPrimeFast_iff_prime {n : ℕ} (hn : n ≤ 1000) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hlt
  · constructor
    · intro h; simp at h
    · intro hp; have := hp.two_le; omega
  · rw [isPrimeFast_loop_eq_true_iff n 2 35 (by omega)]
    rw [Nat.prime_def]
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      intro d hdvd
      by_contra hne
      push Not at hne
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_ge2 : 2 ≤ d := by omega
      have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne.2
      obtain ⟨q, hq⟩ := hdvd
      have hq_ge2 : 2 ≤ q := by
        by_contra hq1
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      rcases le_or_gt d q with hdq | hqd
      · exact h d hd_ge2 (by nlinarith) ⟨q, hq⟩
      · exact h q hq_ge2 (by nlinarith) ⟨d, by linarith⟩
    · intro ⟨_, hdiv⟩ k hk2 hkn hdvd
      rcases hdiv k hdvd with rfl | rfl
      · omega
      · nlinarith

private lemma primes1000_nodup : primes1000.Nodup := by
  have h : primes1000.Pairwise (· < ·) := by decide +kernel
  exact h.imp (fun hlt => ne_of_lt hlt)

private lemma mem_primes1000_iff {p : ℕ} : p ∈ primes1000 ↔ p ≤ 1000 ∧ p.Prime := by
  have hcheck : ∀ k ∈ List.range 1001, (k ∈ primes1000) ↔ isPrimeFast k = true := by decide +kernel
  have hle : ∀ k ∈ primes1000, k ≤ 1000 := by decide +kernel
  constructor
  · intro hp
    have hpk := hle p hp
    have hmem : p ∈ List.range 1001 := List.mem_range.mpr (by omega)
    have hfast : isPrimeFast p = true := (hcheck p hmem).mp hp
    exact ⟨hpk, (isPrimeFast_iff_prime hpk).mp hfast⟩
  · intro ⟨hpk, hp⟩
    have hmem : p ∈ List.range 1001 := List.mem_range.mpr (by omega)
    have hfast : isPrimeFast p = true := (isPrimeFast_iff_prime hpk).mpr hp
    exact (hcheck p hmem).mpr hfast

private lemma primes1000_toFinset :
    primes1000.toFinset = (Finset.range 1001).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, mem_primes1000_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

private def checkPrimorialSmall (m maxM w pow5 pow16 : ℕ) : Bool :=
  if m > maxM then true
  else
    let w' := if isPrimeFast m then w * m else w
    if w' * pow5 ≤ pow16 then
      checkPrimorialSmall (m + 1) maxM w' (pow5 * 5) (pow16 * 16)
    else false
termination_by maxM + 1 - m

private lemma checkPrimorialSmall_sound (m maxM w pow5 pow16 : ℕ)
    (hmax : maxM ≤ 1000)
    (hw : w = if m = 0 then 1 else primorial (m - 1))
    (h5 : pow5 = 5 ^ m) (h16 : pow16 = 16 ^ m)
    (hok : checkPrimorialSmall m maxM w pow5 pow16 = true) :
    ∀ k, m ≤ k → k ≤ maxM → primorial k * 5 ^ k ≤ 16 ^ k := by
  unfold checkPrimorialSmall at hok
  by_cases hgt : m > maxM
  · intro k hmk hkmax; omega
  · rw [if_neg hgt] at hok
    set w' := if isPrimeFast m = true then w * m else w
    have hle : w' * pow5 ≤ pow16 ∧
        checkPrimorialSmall (m + 1) maxM w' (pow5 * 5) (pow16 * 16) = true := by
      dsimp only at hok
      by_cases h : w' * pow5 ≤ pow16
      · rw [if_pos h] at hok; exact ⟨h, hok⟩
      · rw [if_neg h] at hok; simp at hok
    have hw' : w' = primorial m := by
      dsimp only [w']
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [isPrimeFast, hw]
        decide
      · have hm1 : m - 1 + 1 = m := by omega
        have hstep : primorial m = if m.Prime then primorial (m - 1) * m else primorial (m - 1) := by
          unfold primorial
          rw [show m + 1 = (m - 1 + 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
          rw [hm1]
          split_ifs with hp
          · rw [Finset.prod_insert (by simp), mul_comm]
          · rfl
        have hw_val : w = primorial (m - 1) := by rw [hw, if_neg (by omega)]
        rw [hstep, hw_val]
        have hiff := isPrimeFast_iff_prime (by omega : m ≤ 1000)
        by_cases hp : m.Prime
        · rw [if_pos hp, if_pos (hiff.mpr hp)]
        · rw [if_neg hp, if_neg (fun h => hp (hiff.mp h))]
    have hrec := checkPrimorialSmall_sound (m + 1) maxM w' (pow5 * 5) (pow16 * 16)
      hmax (by simp [hw']) (by rw [h5, pow_succ]) (by rw [h16, pow_succ]) hle.2
    intro k hmk hkmax
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · rw [← hw', ← h5, ← h16]
      exact hle.1
    · exact hrec k hlt hkmax
termination_by maxM + 1 - m

private lemma primorial_five_le_sixteen_small (m : ℕ) (hm : m ≤ 240) :
    primorial m * 5 ^ m ≤ 16 ^ m := by
  have hok : checkPrimorialSmall 0 240 1 1 1 = true := by decide +kernel
  exact checkPrimorialSmall_sound 0 240 1 1 1 (by omega) rfl rfl rfl hok m (Nat.zero_le m) hm

private lemma chebyshev30_factorial_dvd (m : ℕ) :
    (∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p) *
        ((m / 2).factorial * (m / 3).factorial * (m / 5).factorial) ≤
      m.factorial * (m / 30).factorial := by
  set P := (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime
  have hP_ne : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => ((Finset.mem_filter.mp hp).2 : p.Prime).ne_zero)
  have hF235_ne : (m / 2).factorial * (m / 3).factorial * (m / 5).factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
  have hA_ne : (∏ p ∈ P, p) * ((m / 2).factorial * (m / 3).factorial * (m / 5).factorial) ≠ 0 :=
    mul_ne_zero hP_ne hF235_ne
  have hB_pos : 0 < m.factorial * (m / 30).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.le_of_dvd hB_pos ?_
  rw [← Nat.factorization_le_iff_dvd hA_ne hB_pos.ne']
  intro q
  by_cases hq : q.Prime
  · rw [Nat.factorization_mul hP_ne hF235_ne,
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have hPfac : (∏ p ∈ P, p).factorization q = if q ∈ P then 1 else 0 := by
      rw [Nat.factorization_prod (fun p hp => ((Finset.mem_filter.mp hp).2 : p.Prime).ne_zero)]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
      by_cases hmem : q ∈ P
      · rw [if_pos hmem, Finset.sum_eq_single q]
        · exact hq.factorization_self
        · intro p hp hpq
          have hp' : p.Prime := (Finset.mem_filter.mp hp).2
          rw [hp'.factorization, Finsupp.single_eq_of_ne hpq.symm]
        · intro hnot; exact (hnot hmem).elim
      · rw [if_neg hmem]
        apply Finset.sum_eq_zero
        intro p hp
        have hp' : p.Prime := (Finset.mem_filter.mp hp).2
        have hpq : p ≠ q := fun h => hmem (h ▸ hp)
        rw [hp'.factorization, Finsupp.single_eq_of_ne hpq.symm]
    rw [hPfac]
    set b := Nat.log q m + 2
    have hb0 : Nat.log q m < b := by omega
    have hb2 : Nat.log q (m / 2) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self m 2)) hb0
    have hb3 : Nat.log q (m / 3) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self m 3)) hb0
    have hb5 : Nat.log q (m / 5) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self m 5)) hb0
    have hb30 : Nat.log q (m / 30) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self m 30)) hb0
    rw [Nat.factorization_factorial hq hb0, Nat.factorization_factorial hq hb2,
      Nat.factorization_factorial hq hb3, Nat.factorization_factorial hq hb5,
      Nat.factorization_factorial hq hb30]
    have hdiv : ∀ d i, m / d / q ^ i = m / q ^ i / d := fun d i => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp_rw [hdiv]
    have h1mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hsum_ge : ∀ i ∈ Finset.Ico 1 b,
        (if i = 1 ∧ q ∈ P then 1 else 0) +
          (m / q ^ i / 2 + m / q ^ i / 3 + m / q ^ i / 5) ≤
        m / q ^ i + m / q ^ i / 30 := by
      intro i _
      split_ifs with h1q
      · rcases h1q with ⟨rfl, hqP⟩
        have hqIco := (Finset.mem_filter.mp hqP).1
        rw [Finset.mem_Ico] at hqIco
        rw [pow_one]
        have h1 : 1 ≤ m / q := Nat.div_pos (by omega) hq.pos
        have h5 : m / q ≤ 5 := by
          have : m < 6 * q := by omega
          exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        omega
      · omega
    have htot := Finset.sum_le_sum hsum_ge
    simp only [Finset.sum_add_distrib] at htot
    have hdelta : (∑ i ∈ Finset.Ico 1 b, if i = 1 ∧ q ∈ P then 1 else 0) = if q ∈ P then 1 else 0 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi
        simp [hi]
      · intro h; exfalso; exact h h1mem
    rw [hdelta] at htot
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma primorial_chebyshev30_step (m : ℕ) (hm : 240 ≤ m) :
    Real.log (primorial m) - Real.log (primorial (m / 6)) ≤
      (5 / 6 : ℝ) * (m : ℝ) * Real.log (16 / 5) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm240 : (240 : ℝ) ≤ m := by exact_mod_cast hm
  have hprim_split : primorial m =
      primorial (m / 6) * ∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p := by
    unfold primorial
    have hsub : Finset.range (m + 1) = Finset.range (m / 6 + 1) ∪ Finset.Ico (m / 6 + 1) (m + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (m / 6 + 1)) (Finset.Ico (m / 6 + 1) (m + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [hsub, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  have hdvd := chebyshev30_factorial_dvd m
  have hlog_ineq :
      Real.log (primorial m) - Real.log (primorial (m / 6)) ≤
        Real.log (m.factorial) + Real.log ((m / 30).factorial) -
          Real.log ((m / 2).factorial) - Real.log ((m / 3).factorial) -
          Real.log ((m / 5).factorial) := by
    have hprod_pos_nat : 0 < ∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p :=
      Finset.prod_pos (fun p hp => ((Finset.mem_filter.mp hp).2 : p.Prime).pos)
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
      exact_mod_cast hprod_pos_nat
    have hlog_le : Real.log (((∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p) *
        ((m / 2).factorial * (m / 3).factorial * (m / 5).factorial) : ℕ) : ℝ) ≤
        Real.log ((m.factorial * (m / 30).factorial : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast mul_pos hprod_pos_nat
          (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
      · exact_mod_cast hdvd
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul hprod_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog_le
    have hps : Real.log (primorial m : ℝ) = Real.log (primorial (m / 6) : ℝ) +
        Real.log ((∏ p ∈ (Finset.Ico (m / 6 + 1) (m + 1)).filter Nat.Prime, p : ℕ) : ℝ) := by
      rw [hprim_split, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast (primorial_pos _).ne') hprod_pos.ne']
    linarith
  have hu_m := log_factorial_upper m (by omega)
  have hu_30 : Real.log ((m / 30).factorial) ≤
      ((m : ℝ) / 30 + 1 / 2) * Real.log ((m : ℝ) / 30) - (m : ℝ) / 30 + 1 := by
    apply log_factorial_upper_real (m / 30) ((m : ℝ) / 30) (by linarith)
    exact_mod_cast Nat.cast_div_le
  have hl_2 : ((m : ℝ) / 2 - 1 / 2) * Real.log ((m : ℝ) / 2) - (m : ℝ) / 2 + 11 / 12 ≤
      Real.log ((m / 2).factorial) := by
    apply log_factorial_lower_sub_one (m / 2) ((m : ℝ) / 2) (by linarith)
    have : m ≤ 2 * (m / 2 + 1) := by omega
    have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) + 1) := by exact_mod_cast this
    linarith
  have hl_3 : ((m : ℝ) / 3 - 1 / 2) * Real.log ((m : ℝ) / 3) - (m : ℝ) / 3 + 11 / 12 ≤
      Real.log ((m / 3).factorial) := by
    apply log_factorial_lower_sub_one (m / 3) ((m : ℝ) / 3) (by linarith)
    have : m ≤ 3 * (m / 3 + 1) := by omega
    have : (m : ℝ) ≤ 3 * ((m / 3 : ℕ) + 1) := by exact_mod_cast this
    linarith
  have hl_5 : ((m : ℝ) / 5 - 1 / 2) * Real.log ((m : ℝ) / 5) - (m : ℝ) / 5 + 11 / 12 ≤
      Real.log ((m / 5).factorial) := by
    apply log_factorial_lower_sub_one (m / 5) ((m : ℝ) / 5) (by linarith)
    have : m ≤ 5 * (m / 5 + 1) := by omega
    have : (m : ℝ) ≤ 5 * ((m / 5 : ℕ) + 1) := by exact_mod_cast this
    linarith
  rw [Real.log_div hm_pos.ne' (by norm_num)] at hu_30 hl_2 hl_3 hl_5
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hlog240 : Real.log 240 = 4 * Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (240 : ℝ) = 2 ^ 4 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogm_lin : Real.log (m : ℝ) ≤ Real.log 240 + (m : ℝ) / 240 - 1 := by
    have hdiv : Real.log ((m : ℝ) / 240) ≤ (m : ℝ) / 240 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hm_pos.ne' (by norm_num)] at hdiv
    linarith
  have h2 := log_two_bounds
  have h3 := log_three_bounds
  have h5 := log_five_bounds
  have h165 := log_16_5_bounds
  nlinarith

private lemma primorial_five_le_sixteen (m : ℕ) : primorial m * 5 ^ m ≤ 16 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 240
    · exact primorial_five_le_sixteen_small m hm
    · push Not at hm
      have h6lt : m / 6 < m := Nat.div_lt_self (by omega) (by norm_num)
      have ih6 := ih (m / 6) h6lt
      have hstep := primorial_chebyshev30_step m (by omega)
      have hlog6 : Real.log (primorial (m / 6) : ℝ) ≤ ((m / 6 : ℕ) : ℝ) * Real.log (16 / 5) := by
        have hpos : (0 : ℝ) < (primorial (m / 6) : ℝ) * (5 : ℝ) ^ (m / 6) := by
          exact_mod_cast mul_pos (primorial_pos _) (pow_pos (by norm_num) _)
        have hle : Real.log ((primorial (m / 6) * 5 ^ (m / 6) : ℕ) : ℝ) ≤
            Real.log ((16 ^ (m / 6) : ℕ) : ℝ) := by
          apply Real.log_le_log (by exact_mod_cast hpos)
          exact_mod_cast ih6
        push_cast at hle
        rw [Real.log_mul (by exact_mod_cast (primorial_pos _).ne') (by positivity),
          Real.log_pow, Real.log_pow] at hle
        rw [Real.log_div (by norm_num) (by norm_num)]
        linarith
      have hdiv6 : ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) / 6 := Nat.cast_div_le
      have hlog165_pos : 0 ≤ Real.log (16 / 5) := by linarith [log_16_5_bounds.1]
      have hlogm : Real.log (primorial m : ℝ) ≤ (m : ℝ) * Real.log (16 / 5) := by
        nlinarith
      rw [Real.log_div (by norm_num) (by norm_num)] at hlogm
      have hle_log : Real.log ((primorial m * 5 ^ m : ℕ) : ℝ) ≤ Real.log ((16 ^ m : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_mul (by exact_mod_cast (primorial_pos _).ne') (by positivity),
          Real.log_pow, Real.log_pow]
        linarith
      have hle_real : ((primorial m * 5 ^ m : ℕ) : ℝ) ≤ ((16 ^ m : ℕ) : ℝ) := by
        by_contra hlt
        push Not at hlt
        have := Real.log_lt_log (by positivity) hlt
        linarith
      exact_mod_cast hle_real

private lemma log_primorial_le (m : ℕ) :
    Real.log (primorial m : ℝ) ≤ (m : ℝ) * (116316 / 100000) := by
  have h := primorial_five_le_sixteen m
  have hle : Real.log ((primorial m * 5 ^ m : ℕ) : ℝ) ≤ Real.log ((16 ^ m : ℕ) : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast mul_pos (primorial_pos m) (pow_pos (by norm_num) m))
    exact_mod_cast h
  push_cast at hle
  rw [Real.log_mul (by exact_mod_cast (primorial_pos m).ne') (by positivity),
    Real.log_pow, Real.log_pow] at hle
  have h165 := log_16_5_bounds.2
  rw [Real.log_div (by norm_num) (by norm_num)] at h165
  have hm0 : (0 : ℝ) ≤ m := by positivity
  nlinarith

/-! Section 3: Legendre upper and lower bounds for S(m) = sum_{p <= m} log(p)/p -/

private noncomputable def S (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma log_factorial_eq_sum_factorization (m : ℕ) :
    Real.log (m.factorial : ℝ) =
      ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
        ((m.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
      p ^ (m.factorial.factorization p) = m.factorial := by
    have h1 := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero m)
    rw [Finsupp.prod] at h1
    conv_rhs => rw [← h1]
    symm
    apply Finset.prod_subset
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      have hle : p ≤ m := by
        by_contra hgt
        push Not at hgt
        have h0 := Nat.factorization_factorial_eq_zero_of_lt hgt
        have hne : m.factorial.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr hp
        exact hne h0
      exact ⟨by omega, hp.1⟩
    · intro p _ hpnot
      have h0 : m.factorial.factorization p = 0 := by
        by_contra hne
        exact hpnot (Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    exact_mod_cast pow_ne_zero _ hp'.ne_zero

private lemma div_floor_lower (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) - 1 ≤ ((m / d : ℕ) : ℝ) := by
  have h : m < d * (m / d + 1) := by
    rw [mul_add, mul_one]
    have h1 := Nat.div_add_mod m d
    have h2 := Nat.mod_lt m hd
    linarith
  have hr : (m : ℝ) < (d : ℝ) * (((m / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
  linarith

private lemma factorization_factorial_ge_sum_Ico {p m k : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.Ico 1 (k + 1), m / p ^ i ≤ m.factorial.factorization p := by
  set b := max (Nat.log p m + 1) (k + 1)
  have hb : Nat.log p m < b := lt_of_lt_of_le (Nat.lt_add_one _) (le_max_left _ _)
  rw [Nat.factorization_factorial hp hb]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (le_max_right _ _))

private lemma S_upper (m : ℕ) (hm : 1 ≤ m) :
    S m ≤ Real.log (m : ℝ) - 1 / 2 + (Real.log (m : ℝ) / 2 + 18) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  let hpTerm (p : ℕ) : ℕ :=
    if p = 2 then m / 4 + m / 8 + m / 16 + m / 32 + m / 64
    else if p = 3 then m / 9 + m / 27 + m / 81
    else if p = 5 then m / 25 + m / 125
    else if p = 7 then m / 49
    else if p = 11 then m / 121
    else if p = 13 then m / 169
    else 0
  have hfac_ge : ∀ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
      m / p + hpTerm p ≤ m.factorial.factorization p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    dsimp [hpTerm]
    split_ifs with h2 h3 h5 h7 h11 h13
    · subst h2
      have h := factorization_factorial_ge_sum_Ico hp' (k := 6) (m := m)
      have hico : Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} := by decide
      rw [hico] at h
      simp at h
      omega
    · subst h3
      have h := factorization_factorial_ge_sum_Ico hp' (k := 4) (m := m)
      have hico : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
      rw [hico] at h
      simp at h
      omega
    · subst h5
      have h := factorization_factorial_ge_sum_Ico hp' (k := 3) (m := m)
      have hico : Finset.Ico 1 4 = {1, 2, 3} := by decide
      rw [hico] at h
      simp at h
      omega
    · subst h7
      have h := factorization_factorial_ge_sum_Ico hp' (k := 2) (m := m)
      have hico : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico] at h
      simp at h
      omega
    · subst h11
      have h := factorization_factorial_ge_sum_Ico hp' (k := 2) (m := m)
      have hico : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico] at h
      simp at h
      omega
    · subst h13
      have h := factorization_factorial_ge_sum_Ico hp' (k := 2) (m := m)
      have hico : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hico] at h
      simp at h
      omega
    · have h := factorization_factorial_ge_sum_Ico hp' (k := 1) (m := m)
      have hico : Finset.Ico 1 2 = {1} := by decide
      rw [hico] at h; simp at h; omega
  set Pm := (Finset.range (m + 1)).filter Nat.Prime
  set HPset : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hhp_eq :
      ∑ p ∈ Pm, (hpTerm p : ℝ) * Real.log p = ∑ p ∈ HPset, (hpTerm p : ℝ) * Real.log p := by
    have h1 : ∑ p ∈ Pm ∩ HPset, (hpTerm p : ℝ) * Real.log p =
        ∑ p ∈ Pm, (hpTerm p : ℝ) * Real.log p := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro p hp hnot
      have hnotHP : p ∉ HPset := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
      simp only [HPset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotHP
      dsimp [hpTerm]
      simp [hnotHP.1, hnotHP.2.1, hnotHP.2.2.1, hnotHP.2.2.2.1, hnotHP.2.2.2.2.1, hnotHP.2.2.2.2.2]
    have h2 : ∑ p ∈ Pm ∩ HPset, (hpTerm p : ℝ) * Real.log p =
        ∑ p ∈ HPset, (hpTerm p : ℝ) * Real.log p := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro p hp hnot
      have hnotPm : p ∉ Pm := fun h => hnot (Finset.mem_inter.mpr ⟨h, hp⟩)
      simp only [HPset, Finset.mem_insert, Finset.mem_singleton] at hp
      have hprime : p.Prime := by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hgt : m < p := by
        by_contra hle
        exact hnotPm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
      have hz : hpTerm p = 0 := by
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp [hpTerm]; simp; omega
      simp [hz]
    linarith
  have hlog_ge :
      (∑ p ∈ Pm, ((m / p : ℕ) : ℝ) * Real.log p) +
        (∑ p ∈ HPset, (hpTerm p : ℝ) * Real.log p) ≤
      Real.log (m.factorial : ℝ) := by
    rw [log_factorial_eq_sum_factorization m, ← hhp_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hle : (((m / p + hpTerm p : ℕ) : ℝ)) ≤ (m.factorial.factorization p : ℝ) := by
      exact_mod_cast hfac_ge p hp
    push_cast at hle
    nlinarith
  -- Lower bound first sum by m * S m - log(primorial m)
  have hfirst : (m : ℝ) * S m - Real.log (primorial m : ℝ) ≤
      ∑ p ∈ Pm, ((m / p : ℕ) : ℝ) * Real.log p := by
    have hprim_log : Real.log (primorial m : ℝ) = ∑ p ∈ Pm, Real.log (p : ℝ) := by
      unfold primorial
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
    rw [S, Finset.mul_sum, hprim_log, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hfl := div_floor_lower m p hp'.pos
    have heq : (m : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((m : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfl hlp
  -- Lower bound second sum over HPset
  have hsecond : (6638 / 10000 : ℝ) * (m : ℝ) - 17 ≤
      ∑ p ∈ HPset, (hpTerm p : ℝ) * Real.log p := by
    have hsum_exp : ∑ p ∈ HPset, (hpTerm p : ℝ) * Real.log p =
        (hpTerm 2 : ℝ) * Real.log 2 + (hpTerm 3 : ℝ) * Real.log 3 +
        (hpTerm 5 : ℝ) * Real.log 5 + (hpTerm 7 : ℝ) * Real.log 7 +
        (hpTerm 11 : ℝ) * Real.log 11 + (hpTerm 13 : ℝ) * Real.log 13 := by
      dsimp [HPset]
      simp [Finset.sum_insert, Finset.sum_singleton]
      ring
    rw [hsum_exp]
    have ht2 : (31 / 64 : ℝ) * (m : ℝ) - 5 ≤ (hpTerm 2 : ℝ) := by
      have : hpTerm 2 = m / 4 + m / 8 + m / 16 + m / 32 + m / 64 := rfl
      rw [this]; push_cast
      have h4 := div_floor_lower m 4 (by norm_num)
      have h8 := div_floor_lower m 8 (by norm_num)
      have h16 := div_floor_lower m 16 (by norm_num)
      have h32 := div_floor_lower m 32 (by norm_num)
      have h64 := div_floor_lower m 64 (by norm_num)
      norm_num at h4 h8 h16 h32 h64; linarith
    have ht3 : (13 / 81 : ℝ) * (m : ℝ) - 3 ≤ (hpTerm 3 : ℝ) := by
      have : hpTerm 3 = m / 9 + m / 27 + m / 81 := rfl
      rw [this]; push_cast
      have h9 := div_floor_lower m 9 (by norm_num)
      have h27 := div_floor_lower m 27 (by norm_num)
      have h81 := div_floor_lower m 81 (by norm_num)
      norm_num at h9 h27 h81; linarith
    have ht5 : (6 / 125 : ℝ) * (m : ℝ) - 2 ≤ (hpTerm 5 : ℝ) := by
      have : hpTerm 5 = m / 25 + m / 125 := rfl
      rw [this]; push_cast
      have h25 := div_floor_lower m 25 (by norm_num)
      have h125 := div_floor_lower m 125 (by norm_num)
      norm_num at h25 h125; linarith
    have ht7 : (1 / 49 : ℝ) * (m : ℝ) - 1 ≤ (hpTerm 7 : ℝ) := by
      have : hpTerm 7 = m / 49 := rfl
      rw [this]
      have h49 := div_floor_lower m 49 (by norm_num)
      norm_num at h49; linarith
    have ht11 : (1 / 121 : ℝ) * (m : ℝ) - 1 ≤ (hpTerm 11 : ℝ) := by
      have : hpTerm 11 = m / 121 := rfl
      rw [this]
      have h121 := div_floor_lower m 121 (by norm_num)
      norm_num at h121; linarith
    have ht13 : (1 / 169 : ℝ) * (m : ℝ) - 1 ≤ (hpTerm 13 : ℝ) := by
      have : hpTerm 13 = m / 169 := rfl
      rw [this]
      have h169 := div_floor_lower m 169 (by norm_num)
      norm_num at h169; linarith
    obtain ⟨h2l, h2u⟩ := log_two_bounds
    obtain ⟨h3l, h3u⟩ := log_three_bounds
    obtain ⟨h5l, h5u⟩ := log_five_bounds
    obtain ⟨h7l, h7u⟩ := log_seven_bounds
    obtain ⟨h11l, h11u⟩ := log_eleven_bounds
    obtain ⟨h13l, h13u⟩ := log_thirteen_bounds
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have hprim := log_primorial_le m
  have hst := log_factorial_upper m hm
  have hmul : (m : ℝ) * S m ≤ (m : ℝ) * (Real.log (m : ℝ) - 1 / 2) + (Real.log (m : ℝ) / 2 + 18) := by
    nlinarith
  have hdiv := (div_le_div_iff_of_pos_right hm_pos).mpr hmul
  rw [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  exact hdiv

private lemma prime_mod_six_of_gt_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have h3' : ¬ 3 ∣ p := fun hd => by
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

private lemma div3_inj_on_primes_gt_three {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q) (heq : p / 3 = q / 3) :
    p = q := by
  have hpm := prime_mod_six_of_gt_three hp hp3
  have hqm := prime_mod_six_of_gt_three hq hq3
  omega

private lemma sum_log_div_p_mul_pred_le_50 (m : ℕ) :
    ∑ p ∈ ((Finset.range (m + 1)).filter Nat.Prime).filter (· ≤ 50),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 74 / 100 := by
  set S50 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
  have hsub : ((Finset.range (m + 1)).filter Nat.Prime).filter (· ≤ 50) ⊆ S50 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hmem : p ∈ primes1000 := mem_primes1000_iff.mpr ⟨by omega, hp.1.2⟩
    have h50 : ∀ x ∈ primes1000, x ≤ 50 → x ∈ S50 := by decide +kernel
    exact h50 p hmem hp.2
  have hle_sum :
      ∑ p ∈ ((Finset.range (m + 1)).filter Nat.Prime).filter (· ≤ 50),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ p ∈ S50, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hp2 : 2 ≤ p := by
      simp only [S50, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  refine hle_sum.trans ?_
  have hexp : ∑ p ∈ S50, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      Real.log 2 / 2 + Real.log 3 / 6 + Real.log 5 / 20 + Real.log 7 / 42 +
      Real.log 11 / 110 + Real.log 13 / 156 + Real.log 17 / 272 + Real.log 19 / 342 +
      Real.log 23 / 506 + Real.log 29 / 812 + Real.log 31 / 930 + Real.log 37 / 1332 +
      Real.log 41 / 1640 + Real.log 43 / 1806 + Real.log 47 / 2162 := by
    dsimp [S50]
    simp [Finset.sum_insert, Finset.sum_singleton]
    norm_num
    ring
  rw [hexp]
  have h2 := log_two_bounds.2
  have h3 := log_three_bounds.2
  have h5 := log_five_bounds.2
  have h7 := log_seven_bounds.2
  have h11 := log_eleven_bounds.2
  have h13 := log_thirteen_bounds.2
  have h17 : Real.log 17 ≤ Real.log 2 + 2 * Real.log 3 := by
    calc Real.log 17 ≤ Real.log (2 * 3 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 2 + 2 * Real.log 3 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have h19 : Real.log 19 ≤ 2 * Real.log 2 + Real.log 5 := by
    calc Real.log 19 ≤ Real.log (2 ^ 2 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 + Real.log 5 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have h23 : Real.log 23 ≤ 3 * Real.log 2 + Real.log 3 := by
    calc Real.log 23 ≤ Real.log (2 ^ 3 * 3) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 + Real.log 3 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have h29 : Real.log 29 ≤ Real.log 2 + Real.log 3 + Real.log 5 := by
    calc Real.log 29 ≤ Real.log (2 * 3 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 2 + Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h31 : Real.log 31 ≤ 5 * Real.log 2 := by
    calc Real.log 31 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have h37 : Real.log 37 ≤ 3 * Real.log 2 + Real.log 5 := by
    calc Real.log 37 ≤ Real.log (2 ^ 3 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 3 * Real.log 2 + Real.log 5 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have h41 : Real.log 41 ≤ Real.log 2 + Real.log 3 + Real.log 7 := by
    calc Real.log 41 ≤ Real.log (2 * 3 * 7) := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log 2 + Real.log 3 + Real.log 7 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h43 : Real.log 43 ≤ 2 * Real.log 3 + Real.log 5 := by
    calc Real.log 43 ≤ Real.log (3 ^ 2 * 5) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have h47 : Real.log 47 ≤ 4 * Real.log 2 + Real.log 3 := by
    calc Real.log 47 ≤ Real.log (2 ^ 4 * 3) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 + Real.log 3 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  linarith

private lemma sum_log_div_p_mul_pred_gt_50 (m : ℕ) :
    ∑ p ∈ ((Finset.range (m + 1)).filter Nat.Prime).filter (50 < ·),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 10 / 100 := by
  set P2 := ((Finset.range (m + 1)).filter Nat.Prime).filter (50 < ·)
  let g : ℕ → ℝ := fun j =>
    (55 / 81 : ℝ) * (1 / Real.sqrt (3 * (j : ℝ) - 2) - 1 / Real.sqrt (3 * (j : ℝ) + 1))
  have hterm : ∀ p ∈ P2,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ g (p / 3) := by
    intro p hp
    simp only [P2, Finset.mem_filter, Finset.mem_range] at hp
    have hprime := hp.1.2
    have hp50 : 50 < p := hp.2
    have hmod := prime_mod_six_of_gt_three hprime (by omega)
    have hp53 : 53 ≤ p := by omega
    set j := p / 3
    have hj17 : 17 ≤ j := by omega
    have h3j_le : 3 * j + 1 ≤ p := by omega
    have hp_pred : 54 * (3 * j + 1) ≤ 55 * (p - 1) := by
      -- If j = 17, p = 53 so p - 1 = 52 = 3*17 + 1; if j >= 18, 3*j + 1 >= 55 so 54*(3j+1) <= 55*(3j) <= 55*(p-1)
      omega
    set a : ℝ := 3 * (j : ℝ) - 2
    set b : ℝ := 3 * (j : ℝ) + 1
    have ha : (49 : ℝ) ≤ a := by
      have : (17 : ℝ) ≤ j := by exact_mod_cast hj17
      dsimp [a]; linarith
    have hb : (52 : ℝ) ≤ b := by dsimp [a, b] at *; linarith
    have hba : b - a = 3 := by dsimp [a, b]; ring
    have hbp : b ≤ (p : ℝ) := by
      have : (3 * (j : ℝ) + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3j_le
      dsimp [b]; linarith
    have hp_pred_r : (54 / 55 : ℝ) * b ≤ (p : ℝ) - 1 := by
      have hnat : ((54 * (3 * j + 1) : ℕ) : ℝ) ≤ ((55 * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hp_pred
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
      push_cast at hnat
      rw [hp1] at hnat
      dsimp [b]; linarith
    have hp_pos : (0 : ℝ) < p := by positivity
    have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hsqrt_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_ab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt (by linarith)
    have hsqrt_bp : Real.sqrt b ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hbp
    have hstep1 : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
      have hlog := log_le_sqrt hp_pos
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hden2 : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      rw [div_le_div_iff₀ hden hden2]
      calc Real.log (p : ℝ) * (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
          ≤ Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_right hlog (by nlinarith)
        _ = 1 * ((p : ℝ) * ((p : ℝ) - 1)) := by
            calc Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
                = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * ((p : ℝ) - 1) := by ring
              _ = 1 * ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hsq]; ring
    have hstep2 : 1 / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
        (55 / 54 : ℝ) * (1 / (Real.sqrt b * b)) := by
      have hden1 : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hden2 : 0 < Real.sqrt b * b := by positivity
      have hcmp : (54 / 55 : ℝ) * (Real.sqrt b * b) ≤ Real.sqrt (p : ℝ) * ((p : ℝ) - 1) := by
        calc (54 / 55 : ℝ) * (Real.sqrt b * b)
            = Real.sqrt b * ((54 / 55 : ℝ) * b) := by ring
          _ ≤ Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
              mul_le_mul hsqrt_bp hp_pred_r (by positivity) hsqrt_p.le
      rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
      linarith
    have hstep3 : 1 / (Real.sqrt b * b) ≤ (2 / 3 : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b) := by
      have hdiff : 1 / Real.sqrt a - 1 / Real.sqrt b =
          3 / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
        have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
        have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (by linarith)
        have hne_sum : Real.sqrt a + Real.sqrt b ≠ 0 := by linarith
        field_simp [hsqrt_a.ne', hsqrt_b.ne', hne_sum]
        nlinarith [hsqa, hsqb, hba]
      rw [hdiff]
      have hden_le : Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) ≤
          2 * (Real.sqrt b * b) := by
        have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (by linarith)
        have h1 : Real.sqrt a * Real.sqrt b ≤ b := by nlinarith
        have h2 : Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt b := by linarith
        calc Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)
            ≤ b * (2 * Real.sqrt b) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 * (Real.sqrt b * b) := by ring
      have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by positivity
      have hb_pos : 0 < Real.sqrt b * b := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hb_pos hden_pos]
      linarith
    dsimp [g]
    have hcomb : (55 / 54 : ℝ) * ((2 / 3 : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b)) =
        (55 / 81 : ℝ) * (1 / Real.sqrt a - 1 / Real.sqrt b) := by ring
    linarith
  have hle_img : ∑ p ∈ P2, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ p ∈ P2, g (p / 3) := Finset.sum_le_sum hterm
  have hinj : Set.InjOn (fun p => p / 3) (P2 : Set ℕ) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, P2, Finset.mem_filter] at hp hq
    exact div3_inj_on_primes_gt_three hp.1.2 hq.1.2 (by omega) (by omega) heq
  rw [← Finset.sum_image (f := g) hinj] at hle_img
  have himg_sub : P2.image (fun p => p / 3) ⊆ Finset.Ico 17 (m / 3 + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    simp only [P2, Finset.mem_filter, Finset.mem_range] at hp
    have hmod := prime_mod_six_of_gt_three hp.1.2 (by omega)
    rw [Finset.mem_Ico]
    omega
  have hg_nonneg : ∀ j ∈ Finset.Ico 17 (m / 3 + 1), 0 ≤ g j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjr : (17 : ℝ) ≤ j := by exact_mod_cast hj.1
    dsimp [g]
    have hle : Real.sqrt (3 * (j : ℝ) - 2) ≤ Real.sqrt (3 * (j : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < Real.sqrt (3 * (j : ℝ) - 2) := Real.sqrt_pos.mpr (by linarith)
    have hinv : 1 / Real.sqrt (3 * (j : ℝ) + 1) ≤ 1 / Real.sqrt (3 * (j : ℝ) - 2) :=
      one_div_le_one_div_of_le hpos hle
    nlinarith
  have hle_ico : ∑ j ∈ P2.image (fun p => p / 3), g j ≤ ∑ j ∈ Finset.Ico 17 (m / 3 + 1), g j :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun j hj _ => hg_nonneg j hj)
  -- Telescope sum_{j = 17}^{K-1} g j
  have htele : ∀ K : ℕ, ∑ j ∈ Finset.Ico 17 K, g j ≤ (55 / 81 : ℝ) * (1 / 7) := by
    intro K
    by_cases hK : K ≤ 17
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      norm_num
    · push Not at hK
      have hsum_eq : ∀ n : ℕ, 17 ≤ n →
          ∑ j ∈ Finset.Ico 17 n,
            (1 / Real.sqrt (3 * (j : ℝ) - 2) - 1 / Real.sqrt (3 * (j : ℝ) + 1)) =
          1 / Real.sqrt 49 - 1 / Real.sqrt (3 * (n : ℝ) - 2) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base =>
          simp
          norm_num
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          push_cast
          have heq : 3 * ((k : ℝ) + 1) - 2 = 3 * (k : ℝ) + 1 := by ring
          rw [heq]
          ring
      have hsum_g : ∑ j ∈ Finset.Ico 17 K, g j =
          (55 / 81 : ℝ) * (1 / Real.sqrt 49 - 1 / Real.sqrt (3 * (K : ℝ) - 2)) := by
        dsimp [g]
        rw [← Finset.mul_sum, hsum_eq K hK.le]
      rw [hsum_g]
      have h49 : Real.sqrt 49 = 7 := by
        rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h49]
      have hpos : 0 ≤ 1 / Real.sqrt (3 * (K : ℝ) - 2) := by positivity
      nlinarith
  have h55 := htele (m / 3 + 1)
  linarith

private lemma S_lower (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) - 184 / 100 ≤ S m := by
  have hm_pos : (0 : ℝ) < m := by positivity
  set Pm := (Finset.range (m + 1)).filter Nat.Prime
  have hlog_le : Real.log (m.factorial : ℝ) ≤
      (m : ℝ) * S m +
        (m : ℝ) * ∑ p ∈ Pm, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_factorization m, S, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hfac := Nat.factorization_factorial_le_div_pred hp' m
    have hfac_r : ((m.factorial.factorization p : ℕ) : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1) := by
      have h1 : ((m.factorial.factorization p : ℕ) : ℝ) ≤ ((m / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hfac
      have h2 : ((m / (p - 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hp'.one_lt.le
      rw [hp1] at h2
      linarith
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      linarith
    have hident : (m : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
        (m : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (m : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    rw [← hident]
    exact mul_le_mul_of_nonneg_right hfac_r hlp
  have hsum_split : ∑ p ∈ Pm, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 84 / 100 := by
    have hpart := Finset.sum_filter_add_sum_filter_not Pm (fun p => p ≤ 50)
      (fun p => Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
    have hnot : Pm.filter (fun p => ¬ p ≤ 50) = Pm.filter (50 < ·) := by
      ext p; simp
    rw [hnot] at hpart
    have h1 := sum_log_div_p_mul_pred_le_50 m
    have h2 := sum_log_div_p_mul_pred_gt_50 m
    linarith
  have hst := log_factorial_lower m hm
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hmul : (m : ℝ) * (Real.log (m : ℝ) - 184 / 100) ≤ (m : ℝ) * S m := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hm_pos

private lemma err_term_anti {M t : ℝ} (hM : 1 ≤ M) (hMt : M ≤ t) :
    (Real.log t / 2 + 18) / t ≤ (Real.log M / 2 + 18) / M := by
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := by linarith
  have hlogt : Real.log t ≤ Real.log M + t / M - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht0 hM0)
    rw [Real.log_div ht0.ne' hM0.ne'] at h
    linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM
  rw [div_le_div_iff₀ ht0 hM0]
  have hmul : M * (Real.log t / 2 + 18) ≤ M * (Real.log M / 2 + (t / M) / 2 + 35 / 2) := by
    nlinarith
  have hsimp : M * (Real.log M / 2 + (t / M) / 2 + 35 / 2) =
      M * (Real.log M / 2 + 35 / 2) + t / 2 := by
    field_simp [hM0.ne']
    ring
  nlinarith

private lemma S_sub_le_analytic {M t : ℕ} (hM : 1 ≤ M) (hMt : M ≤ t) :
    S t - S M ≤ Real.log (t : ℝ) - Real.log (M : ℝ) +
      (134 / 100 : ℝ) + (Real.log (M : ℝ) / 2 + 18) / (M : ℝ) := by
  have hu := S_upper t (hM.trans hMt)
  have hl := S_lower M hM
  have herr := err_term_anti (M := (M : ℝ)) (t := (t : ℝ)) (by exact_mod_cast hM) (by exact_mod_cast hMt)
  linarith

/-! Section 4: Discrete Abel summation and quadratic tail product theorem -/

private lemma S_succ_sub (k : ℕ) (hk : 1 ≤ k) :
    S k - S (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
  unfold S
  have hk1 : k - 1 + 1 = k := by omega
  rw [Finset.range_add_one, Finset.filter_insert, hk1]
  split_ifs with hp
  · rw [Finset.sum_insert (by simp)]
    ring
  · ring

private lemma abel_identity (M Y : ℕ) (_hM : 2 ≤ M) (hMY : M < Y) (A : ℕ → ℝ) (hAM : A M = 0) :
    ∑ k ∈ Finset.Ico (M + 1) (Y + 1), (A k - A (k - 1)) / Real.log (k : ℝ) =
      A Y / Real.log (Y : ℝ) +
        ∑ k ∈ Finset.Ico (M + 1) Y,
          A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction Y, hMY using Nat.le_induction with
  | base =>
    simp [hAM]
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hj]
    simp only [Nat.add_sub_cancel]
    ring

private lemma abel_log_identity (M Y : ℕ) (hM : 2 ≤ M) (hMY : M < Y) :
    (Real.log (Y : ℝ) - Real.log (M : ℝ)) / Real.log (Y : ℝ) +
        ∑ k ∈ Finset.Ico (M + 1) Y,
          (Real.log (k : ℝ) - Real.log (M : ℝ)) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) / Real.log ((M + 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Ico (M + 1) Y,
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
  induction Y, hMY using Nat.le_induction with
  | base =>
    simp
  | succ j hj ih =>
    rw [Finset.sum_Ico_succ_top hj, Finset.sum_Ico_succ_top hj]
    have hlogj : Real.log (j : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < j))).ne'
    have hlogj1 : Real.log ((j + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))).ne'
    have hstep :
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) / Real.log ((j + 1 : ℕ) : ℝ) -
          (Real.log (j : ℝ) - Real.log (M : ℝ)) / Real.log (j : ℝ) +
          (Real.log (j : ℝ) - Real.log (M : ℝ)) *
            (1 / Real.log (j : ℝ) - 1 / Real.log ((j + 1 : ℕ) : ℝ)) =
        (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) / Real.log ((j + 1 : ℕ) : ℝ) := by
      field_simp [hlogj, hlogj1]
      ring
    linarith

private lemma sum_inv_prime_le (M Y : ℕ) (hM : 2 ≤ M) (hMY : M ≤ Y) (D : ℝ) (hD0 : 0 ≤ D)
    (hS : ∀ k, M ≤ k → k ≤ Y → S k - S M ≤ Real.log (k : ℝ) - Real.log (M : ℝ) + D) :
    ∑ p ∈ (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ)) + (D + 1 / (M : ℝ)) / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  rcases eq_or_lt_of_le hMY with rfl | hlt
  · rw [Finset.Ico_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty,
      div_self hlogM_pos.ne', Real.log_one, zero_add]
    positivity
  · set A : ℕ → ℝ := fun k => S k - S M
    have hAM : A M = 0 := sub_self _
    have hsum_eq :
        ∑ p ∈ (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ico (M + 1) (Y + 1), (A k - A (k - 1)) / Real.log (k : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hdiff : A k - A (k - 1) = S k - S (k - 1) := by dsimp [A]; ring
      rw [hdiff, S_succ_sub k (by omega)]
      split_ifs with hp
      · have hlk : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        field_simp [hlk]
      · simp
    rw [hsum_eq, abel_identity M Y hM hlt A hAM]
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have h1 : A Y / Real.log (Y : ℝ) ≤
        (Real.log (Y : ℝ) - Real.log (M : ℝ) + D) / Real.log (Y : ℝ) :=
      div_le_div_of_nonneg_right (hS Y hlt.le le_rfl) hlogY_pos.le
    have h2 : ∑ k ∈ Finset.Ico (M + 1) Y,
          A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico (M + 1) Y,
          (Real.log (k : ℝ) - Real.log (M : ℝ) + D) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
      have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
      exact mul_le_mul_of_nonneg_right (hS k (by omega) (by omega)) hdiff_nonneg
    -- Split D part and log part
    have hD_tele : D / Real.log (Y : ℝ) +
        ∑ k ∈ Finset.Ico (M + 1) Y,
          D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        D / Real.log ((M + 1 : ℕ) : ℝ) := by
      have htele : ∀ n : ℕ, M + 1 ≤ n →
          ∑ k ∈ Finset.Ico (M + 1) n,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 / Real.log ((M + 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          rw [Finset.sum_Ico_succ_top hj, ih]
          ring
      rw [← Finset.mul_sum, htele Y hlt]
      ring
    have hD_le : D / Real.log ((M + 1 : ℕ) : ℝ) ≤ D / Real.log (M : ℝ) := by
      apply div_le_div_of_nonneg_left hD0 hlogM_pos
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ M)
    have hM1_term : (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) / Real.log ((M + 1 : ℕ) : ℝ) ≤
        (1 / (M : ℝ)) / Real.log (M : ℝ) := by
      have hMpos : (0 : ℝ) < M := by positivity
      have hnum : Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ) ≤ 1 / (M : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ)) hMpos)
        rw [Real.log_div (by positivity) hMpos.ne'] at h
        push_cast at h ⊢
        have hsimp : ((M : ℝ) + 1) / (M : ℝ) - 1 = 1 / (M : ℝ) := by
          field_simp [hMpos.ne']; ring
        linarith
      have hlogM1_ge : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
        Real.log_le_log hMpos (by exact_mod_cast Nat.le_succ M)
      calc (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) / Real.log ((M + 1 : ℕ) : ℝ)
          ≤ (1 / (M : ℝ)) / Real.log ((M + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (hlogM_pos.trans_le hlogM1_ge).le
        _ ≤ (1 / (M : ℝ)) / Real.log (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlogM_pos hlogM1_ge
    have hlog_sum :
        ∑ k ∈ Finset.Ico (M + 1) Y,
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ)) := by
      have hterm : ∀ k ∈ Finset.Ico (M + 1) Y,
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
        have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        have h := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
        rw [Real.log_div hlk.ne' hlk1.ne'] at h
        have heq : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
            1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
          field_simp [hlk1.ne']
        rw [heq]
        linarith
      have hle1 := Finset.sum_le_sum hterm
      have htele_log : ∀ n : ℕ, M + 1 ≤ n →
          ∑ k ∈ Finset.Ico (M + 1) n,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
          Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((M + 1 : ℕ) : ℝ)) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ j hj ih =>
          rw [Finset.sum_Ico_succ_top hj, ih]
          ring
      rw [htele_log Y hlt] at hle1
      have hllM : Real.log (Real.log (M : ℝ)) ≤ Real.log (Real.log ((M + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hlogM_pos (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ M))
      rw [Real.log_div hlogY_pos.ne' hlogM_pos.ne']
      linarith
    have hsplit_sum :
        (Real.log (Y : ℝ) - Real.log (M : ℝ) + D) / Real.log (Y : ℝ) +
          ∑ k ∈ Finset.Ico (M + 1) Y,
            (Real.log (k : ℝ) - Real.log (M : ℝ) + D) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        ((Real.log (Y : ℝ) - Real.log (M : ℝ)) / Real.log (Y : ℝ) +
          ∑ k ∈ Finset.Ico (M + 1) Y,
            (Real.log (k : ℝ) - Real.log (M : ℝ)) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
        (D / Real.log (Y : ℝ) +
          ∑ k ∈ Finset.Ico (M + 1) Y,
            D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
      rw [add_div]
      have hdist :
          ∑ k ∈ Finset.Ico (M + 1) Y,
            (Real.log (k : ℝ) - Real.log (M : ℝ) + D) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          (∑ k ∈ Finset.Ico (M + 1) Y,
            (Real.log (k : ℝ) - Real.log (M : ℝ)) *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) +
          ∑ k ∈ Finset.Ico (M + 1) Y,
            D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hdist]
      ring
    have hab := abel_log_identity M Y hM hlt
    rw [add_div]
    linarith

private lemma sum_inv_prime_sq_le (M Y : ℕ) (hM : 12 ≤ M) :
    ∑ p ∈ (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      1 / (3 * ((M : ℝ) - 6)) := by
  set P := (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime
  let g : ℕ → ℝ := fun j => (1 / 3 : ℝ) * (1 / (3 * (j : ℝ) - 2) - 1 / (3 * (j : ℝ) + 1))
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ g (p / 3) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
    have hmod := prime_mod_six_of_gt_three hp.2 (by omega)
    set j := p / 3
    have hj4 : 4 ≤ j := by omega
    have h3j_le : 3 * j + 1 ≤ p := by omega
    have hjr : (4 : ℝ) ≤ j := by exact_mod_cast hj4
    have hle_p : 3 * (j : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast h3j_le
    have ha : (0 : ℝ) < 3 * (j : ℝ) - 2 := by linarith
    have hb : (0 : ℝ) < 3 * (j : ℝ) + 1 := by linarith
    have hg_eq : g j = 1 / ((3 * (j : ℝ) - 2) * (3 * (j : ℝ) + 1)) := by
      dsimp [g]
      field_simp [ha.ne', hb.ne']
      ring
    rw [hg_eq]
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    nlinarith
  have hle1 := Finset.sum_le_sum hterm
  have hinj : Set.InjOn (fun p => p / 3) (P : Set ℕ) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_Ico] at hp hq
    exact div3_inj_on_primes_gt_three hp.2 hq.2 (by omega) (by omega) heq
  rw [← Finset.sum_image (f := g) hinj] at hle1
  set j0 := M / 3
  have hj0_ge : 4 ≤ j0 := by omega
  have himg_sub : P.image (fun p => p / 3) ⊆ Finset.Ico j0 (Y / 3 + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
    rw [Finset.mem_Ico]
    omega
  have hg_nonneg : ∀ j ∈ Finset.Ico j0 (Y / 3 + 1), 0 ≤ g j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hjr : (4 : ℝ) ≤ j := by exact_mod_cast (hj0_ge.trans hj.1)
    dsimp [g]
    have ha : (0 : ℝ) < 3 * (j : ℝ) - 2 := by linarith
    have hinv : 1 / (3 * (j : ℝ) + 1) ≤ 1 / (3 * (j : ℝ) - 2) :=
      one_div_le_one_div_of_le ha (by linarith)
    linarith
  have hle2 : ∑ j ∈ P.image (fun p => p / 3), g j ≤ ∑ j ∈ Finset.Ico j0 (Y / 3 + 1), g j :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun j hj _ => hg_nonneg j hj)
  have htele : ∀ K : ℕ, ∑ j ∈ Finset.Ico j0 K, g j ≤ 1 / (3 * (3 * (j0 : ℝ) - 2)) := by
    intro K
    by_cases hK : K ≤ j0
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      have hj0r : (4 : ℝ) ≤ j0 := by exact_mod_cast hj0_ge
      have : (0 : ℝ) < 3 * (j0 : ℝ) - 2 := by linarith
      positivity
    · push Not at hK
      have hsum_eq : ∀ n : ℕ, j0 ≤ n →
          ∑ j ∈ Finset.Ico j0 n, (1 / (3 * (j : ℝ) - 2) - 1 / (3 * (j : ℝ) + 1)) =
          1 / (3 * (j0 : ℝ) - 2) - 1 / (3 * (n : ℝ) - 2) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          push_cast
          have heq : 3 * ((k : ℝ) + 1) - 2 = 3 * (k : ℝ) + 1 := by ring
          rw [heq]
          ring
      dsimp [g]
      rw [← Finset.mul_sum, hsum_eq K hK.le]
      have hj0r : (4 : ℝ) ≤ j0 := by exact_mod_cast hj0_ge
      have hKr : (4 : ℝ) ≤ K := by exact_mod_cast (hj0_ge.trans hK.le)
      have hK_pos : (0 : ℝ) < 3 * (K : ℝ) - 2 := by linarith
      have hj0_pos : (0 : ℝ) < 3 * (j0 : ℝ) - 2 := by linarith
      have hpos : 0 ≤ 1 / (3 * (K : ℝ) - 2) := by positivity
      have heq : (1 / 3 : ℝ) * (1 / (3 * (j0 : ℝ) - 2)) = 1 / (3 * (3 * (j0 : ℝ) - 2)) := by
        field_simp [hj0_pos.ne']
      nlinarith
  have hle3 := htele (Y / 3 + 1)
  have hM_cmp : (M : ℝ) - 6 ≤ 3 * (j0 : ℝ) - 2 := by
    have : M ≤ 3 * j0 + 2 := by omega
    have hr : (M : ℝ) ≤ 3 * (j0 : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hM6_pos : (0 : ℝ) < 3 * ((M : ℝ) - 6) := by
    have : (12 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hle4 : 1 / (3 * (3 * (j0 : ℝ) - 2)) ≤ 1 / (3 * ((M : ℝ) - 6)) :=
    one_div_le_one_div_of_le hM6_pos (by linarith)
  linarith

private lemma log_tail_prod_le {n M Y : ℕ} (hn : 1 ≤ n) (hM12 : 12 ≤ M) (h2nM : 2 * n ≤ M)
    (hMY : M ≤ Y) (D : ℝ) (hD0 : 0 ≤ D)
    (hS : ∀ k, M ≤ k → k ≤ Y → S k - S M ≤ Real.log (k : ℝ) - Real.log (M : ℝ) + D) :
    Real.log ((∏ p ∈ (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime, (8 * p ^ 2) : ℕ) : ℝ) -
      Real.log ((∏ p ∈ (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime, ((p - n) * (8 * p - n)) : ℕ) : ℝ) ≤
    (9 / 8 : ℝ) * (n : ℝ) *
      (Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ)) + (D + 1 / (M : ℝ)) / Real.log (M : ℝ)) +
      (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) + 1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) *
        (n : ℝ) ^ 2 / (3 * ((M : ℝ) - 6)) := by
  set P := (Finset.Ico (M + 1) (Y + 1)).filter Nat.Prime
  have hlog_lhs :
      Real.log ((∏ p ∈ P, (8 * p ^ 2) : ℕ) : ℝ) -
        Real.log ((∏ p ∈ P, ((p - n) * (8 * p - n)) : ℕ) : ℝ) =
      ∑ p ∈ P, (-Real.log (1 - (n : ℝ) / (p : ℝ)) + (-Real.log (1 - (n : ℝ) / (8 * (p : ℝ))))) := by
    rw [Nat.cast_prod, Nat.cast_prod, Real.log_prod, Real.log_prod, ← Finset.sum_sub_distrib]
    · apply Finset.sum_congr rfl
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hnp : n < p := by omega
      have hpn : ((p - n : ℕ) : ℝ) = (p : ℝ) - (n : ℝ) := Nat.cast_sub hnp.le
      have h8pn : ((8 * p - n : ℕ) : ℝ) = 8 * (p : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hpn_pos : (0 : ℝ) < (p : ℝ) - (n : ℝ) := by
        have : (n : ℝ) < p := by exact_mod_cast hnp
        linarith
      have h8pn_pos : (0 : ℝ) < 8 * (p : ℝ) - (n : ℝ) := by linarith
      push_cast
      rw [hpn, h8pn]
      have h1 : 1 - (n : ℝ) / (p : ℝ) = ((p : ℝ) - (n : ℝ)) / (p : ℝ) := by
        field_simp [hp_pos.ne']
      have h2 : 1 - (n : ℝ) / (8 * (p : ℝ)) = (8 * (p : ℝ) - (n : ℝ)) / (8 * (p : ℝ)) := by
        field_simp [hp_pos.ne']
      rw [h1, h2, Real.log_div hpn_pos.ne' hp_pos.ne',
        Real.log_div h8pn_pos.ne' (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) hp_pos.ne',
        Real.log_mul hpn_pos.ne' h8pn_pos.ne',
        Real.log_pow]
      ring
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
      exact_mod_cast (mul_pos (by omega : 0 < p - n) (by omega : 0 < 8 * p - n)).ne'
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
      exact_mod_cast (mul_pos (by norm_num : 0 < 8) (pow_pos (by omega : 0 < p) 2)).ne'
  rw [hlog_lhs]
  have hM_pos : (0 : ℝ) < M := by positivity
  have hcn1 : (n : ℝ) / (M : ℝ) < 1 := by
    rw [div_lt_one hM_pos]
    exact_mod_cast (by omega : n < M)
  have hcn2 : (n : ℝ) / (8 * (M : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : n < 8 * M)
  have hterm : ∀ p ∈ P,
      -Real.log (1 - (n : ℝ) / (p : ℝ)) + (-Real.log (1 - (n : ℝ) / (8 * (p : ℝ)))) ≤
      (9 / 8 : ℝ) * (n : ℝ) * ((1 : ℝ) / (p : ℝ)) +
        (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) + 1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) *
          (n : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
    have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : M ≤ p)
    have h1 := neg_log_one_sub_le (x := (n : ℝ) / (p : ℝ)) (c := (n : ℝ) / (M : ℝ))
      (by positivity) (div_le_div_of_nonneg_left (by positivity) hM_pos hMp) hcn1
    have h2 := neg_log_one_sub_le (x := (n : ℝ) / (8 * (p : ℝ))) (c := (n : ℝ) / (8 * (M : ℝ)))
      (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) hcn2
    have hsimp : (n : ℝ) / (p : ℝ) + ((n : ℝ) / (p : ℝ)) ^ 2 / (2 * (1 - (n : ℝ) / (M : ℝ))) +
        ((n : ℝ) / (8 * (p : ℝ)) +
          ((n : ℝ) / (8 * (p : ℝ))) ^ 2 / (2 * (1 - (n : ℝ) / (8 * (M : ℝ))))) =
        (9 / 8 : ℝ) * (n : ℝ) * ((1 : ℝ) / (p : ℝ)) +
          (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) + 1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) *
            (n : ℝ) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have h1a : 1 - (n : ℝ) / (M : ℝ) ≠ 0 := by linarith
      have h1b : 1 - (n : ℝ) / (8 * (M : ℝ)) ≠ 0 := by linarith
      field_simp [hp_pos.ne', h1a, h1b]
      ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  conv_rhs at hsum => rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hinv1 := sum_inv_prime_le M Y (by omega) hMY D hD0 hS
  have hinv2 := sum_inv_prime_sq_le M Y hM12
  have hc1_nonneg : 0 ≤ (9 / 8 : ℝ) * (n : ℝ) := by positivity
  have hc2_nonneg : 0 ≤ (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) +
      1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) * (n : ℝ) ^ 2 := by
    have : 0 < 1 - (n : ℝ) / (M : ℝ) := by linarith
    have : 0 < 1 - (n : ℝ) / (8 * (M : ℝ)) := by linarith
    positivity
  have hm1 := mul_le_mul_of_nonneg_left hinv1 hc1_nonneg
  have hm2 := mul_le_mul_of_nonneg_left hinv2 hc2_nonneg
  have hmul_div : (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) +
        1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) * (n : ℝ) ^ 2 * (1 / (3 * ((M : ℝ) - 6))) =
      (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) +
        1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) * (n : ℝ) ^ 2 / (3 * ((M : ℝ) - 6)) := by
    ring
  linarith

/-! Section 5: Purely analytic proof for n >= 200 (Part A) -/

private lemma prod_odd_le_of_same_parity (S : Finset ℕ)
    (hpos : ∀ a ∈ S, 0 < a) (hpar : ∀ a ∈ S, ∀ b ∈ S, a % 2 = b % 2) :
    ∏ i ∈ Finset.range S.card, (2 * i + 1) ≤ ∏ a ∈ S, a := by
  let e := S.orderEmbOfFin rfl
  have hge : ∀ i : Fin S.card, 2 * (i : ℕ) + 1 ≤ e i := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have hm : e ⟨0, hk⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨0, hk⟩
      have h0 := hpos _ hm
      dsimp only
      omega
    | succ k ih =>
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ := e.strictMono (by simp)
      have hm1 : e ⟨k, by omega⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨k, by omega⟩
      have hm2 : e ⟨k + 1, hk⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨k + 1, hk⟩
      have hp := hpar _ hm1 _ hm2
      have hih := ih (by omega)
      dsimp only at hih ⊢
      omega
  have hprod_eq : ∏ a ∈ S, a = ∏ i : Fin S.card, e i := by
    symm
    apply Finset.prod_bij (fun (i : Fin S.card) _ => e i)
    · intro i _; exact S.orderEmbOfFin_mem rfl i
    · intro i _ j _ h; exact e.injective h
    · intro a ha
      have hmem : a ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro _ _; rfl
  rw [hprod_eq, ← Fin.prod_univ_eq_prod_range (fun i => 2 * i + 1)]
  exact Finset.prod_le_prod' (fun i _ => hge i)

private lemma prod_odd_mul_two_pow_fac (m : ℕ) :
    (∏ i ∈ Finset.range m, (2 * i + 1)) * (2 ^ m * m.factorial) = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

private lemma primorial_totient_ge (n : ℕ) (hn : 1 ≤ n) :
    primorial n ≤ n * (primorial n).totient := by
  have htot : ∀ m : ℕ, (primorial m).totient = ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (p - 1) := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      unfold primorial
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
        have hcop : Nat.Coprime (k + 1) (primorial k) := by
          rw [hp.coprime_iff_not_dvd]
          intro hdvd
          have := (hp.dvd_primorial_iff).mp hdvd
          omega
        unfold primorial at hcop ih
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih]
      · exact ih
  rw [htot n]
  clear htot
  induction n, hn using Nat.le_induction with
  | base =>
    decide
  | succ k hk ih =>
    unfold primorial
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have h1 : (k + 1) * primorial k ≤ (k + 1) * (k * ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p - 1)) :=
        Nat.mul_le_mul_left (k + 1) ih
      unfold primorial at h1
      have h2 : k + 1 - 1 = k := by omega
      rw [h2]
      linarith
    · unfold primorial at ih
      calc ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p
          ≤ k * ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p - 1) := ih
        _ ≤ (k + 1) * ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p - 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ k)

private lemma x_log_div_mono {n c : ℝ} (hn : 0 < n) (hc : 1 ≤ c) :
    MonotoneOn (fun x : ℝ => x * (Real.log (n / x) + c)) (Set.Ioc 0 n) := by
  have hderiv : ∀ t ∈ Set.Ioc (0 : ℝ) n,
      HasDerivAt (fun x : ℝ => x * (Real.log (n / x) + c)) (Real.log (n / t) + c - 1) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hq : HasDerivAt (fun x => n / x) (-n / t ^ 2) t := by
      refine ((hasDerivAt_const t n).div (hasDerivAt_id t) ht0.ne').congr_deriv ?_
      simp only [id_eq]; ring
    have hl : HasDerivAt (fun x => Real.log (n / x) + c) (-1 / t) t := by
      refine ((hq.log (div_pos hn ht0).ne').add_const c).congr_deriv ?_
      field_simp [hn.ne', ht0.ne']
    have hmul := (hasDerivAt_id t).mul hl
    refine hmul.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht0.ne']
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 n)
  · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    exact (hderiv t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    rw [(hderiv t ⟨ht.1, ht.2.le⟩).deriv]
    have h1 : 1 ≤ n / t := (one_le_div ht.1).mpr ht.2.le
    have hlog0 : 0 ≤ Real.log (n / t) := Real.log_nonneg h1
    linarith

private lemma mid_prod_bound {n : ℕ} (hn : 200 ≤ n) :
    Real.log ((∏ p ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter Nat.Prime, (8 * p ^ 2) : ℕ) : ℝ) -
      Real.log ((∏ p ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter Nat.Prime, ((p - n) * (8 * p - n)) : ℕ) : ℝ) ≤
    (2773 / 10000 : ℝ) * (n : ℝ) + (1990 / 1000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
  set Q := (Finset.Ico (n + 1) (2 * n + 1)).filter Nat.Prime
  set m := Q.card
  have hn_pos : (0 : ℝ) < n := by positivity
  have hL_ge : (529 / 100 : ℝ) ≤ Real.log (n : ℝ) := by
    have h200 : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    have hl200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hle : Real.log 200 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 := log_two_bounds.1
    have h5 := log_five_bounds.1
    linarith
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hQ : Q = ∅ := Finset.card_eq_zero.mp hm0
    simp [hQ]
    positivity
  · -- Upper bound m: n^m <= prod_{p in Q} p <= choose (2n) n <= 4^n
    have hprod_Q_le : ∏ p ∈ Q, p ≤ 4 ^ n := by
      have hprim_eq : primorial (2 * n) = primorial n * ∏ p ∈ Q, p := by
        unfold primorial
        have hsub : Finset.range (2 * n + 1) = Finset.range (n + 1) ∪ Finset.Ico (n + 1) (2 * n + 1) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) (2 * n + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        rw [hsub, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
      have hle1 : primorial (n + n) ≤ primorial n * Nat.choose (n + n) n :=
        primorial_add_le le_rfl
      rw [show n + n = 2 * n by omega, hprim_eq] at hle1
      have hle2 : ∏ p ∈ Q, p ≤ Nat.choose (2 * n) n :=
        Nat.le_of_mul_le_mul_left hle1 (primorial_pos n)
      have hle3 : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow (2 * n) n
      have hpow : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
      omega
    have hnm_le : n ^ m ≤ 4 ^ n := by
      calc n ^ m = ∏ _p ∈ Q, n := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ Q, p := Finset.prod_le_prod' (fun p hp => by
            simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega)
        _ ≤ 4 ^ n := hprod_Q_le
    have hm_ub : (m : ℝ) ≤ (13863 / 10000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
      have hlog : Real.log ((n ^ m : ℕ) : ℝ) ≤ Real.log ((4 ^ n : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hnm_le
      push_cast at hlog
      rw [Real.log_pow, Real.log_pow] at hlog
      have hlog4 : Real.log 4 ≤ 13863 / 10000 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]
        have := log_two_bounds.2
        norm_num; linarith
      rw [le_div_iff₀ hL_pos]
      nlinarith
    -- Split LHS into prod(p/(p-n)) * prod(8p/(8p-n))
    have hlhs_le :
        Real.log ((∏ p ∈ Q, (8 * p ^ 2) : ℕ) : ℝ) -
          Real.log ((∏ p ∈ Q, ((p - n) * (8 * p - n)) : ℕ) : ℝ) ≤
        (m : ℝ) * Real.log (2 * (n : ℝ)) - Real.log ((∏ p ∈ Q, (p - n) : ℕ) : ℝ) +
          (m : ℝ) * Real.log (8 / 7) := by
      have hprod_num : ∏ p ∈ Q, (8 * p ^ 2) = (∏ p ∈ Q, p) * ∏ p ∈ Q, (8 * p) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro p _; ring
      have hprod_den : ∏ p ∈ Q, ((p - n) * (8 * p - n)) =
          (∏ p ∈ Q, (p - n)) * ∏ p ∈ Q, (8 * p - n) := Finset.prod_mul_distrib
      have hp_pos_all : ∀ p ∈ Q, 0 < p := fun p hp => by
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega
      have hpn_pos_all : ∀ p ∈ Q, 0 < p - n := fun p hp => by
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega
      have h8pn_pos_all : ∀ p ∈ Q, 0 < 8 * p - n := fun p hp => by
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega
      have h1 : ∏ p ∈ Q, p ≤ (2 * n) ^ m := by
        calc ∏ p ∈ Q, p ≤ ∏ _p ∈ Q, (2 * n) := Finset.prod_le_prod' (fun p hp => by
              simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega)
          _ = (2 * n) ^ m := by rw [Finset.prod_const]
      have h2 : 7 ^ m * ∏ p ∈ Q, (8 * p) ≤ 8 ^ m * ∏ p ∈ Q, (8 * p - n) := by
        have h7 : 7 ^ m * ∏ p ∈ Q, (8 * p) = ∏ p ∈ Q, (7 * (8 * p)) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        have h8 : 8 ^ m * ∏ p ∈ Q, (8 * p - n) = ∏ p ∈ Q, (8 * (8 * p - n)) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        rw [h7, h8]
        apply Finset.prod_le_prod'
        intro p hp
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp
        omega
      have hl1 : Real.log ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (2 * (n : ℝ)) := by
        have h := Real.log_le_log (by exact_mod_cast Finset.prod_pos hp_pos_all)
          (by exact_mod_cast h1 : ((∏ p ∈ Q, p : ℕ) : ℝ) ≤ (((2 * n) ^ m : ℕ) : ℝ))
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow] at h
        exact h
      have hl2 : Real.log ((∏ p ∈ Q, (8 * p) : ℕ) : ℝ) -
          Real.log ((∏ p ∈ Q, (8 * p - n) : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (8 / 7) := by
        have h := Real.log_le_log
          (by exact_mod_cast mul_pos (pow_pos (by norm_num) m) (Finset.prod_pos (fun p hp => mul_pos (by norm_num) (hp_pos_all p hp))))
          (by exact_mod_cast h2 : ((7 ^ m * ∏ p ∈ Q, (8 * p) : ℕ) : ℝ) ≤ ((8 ^ m * ∏ p ∈ Q, (8 * p - n) : ℕ) : ℝ))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
          Real.log_mul (by positivity) (by exact_mod_cast (Finset.prod_pos (fun p hp => mul_pos (by norm_num) (hp_pos_all p hp))).ne'),
          Real.log_mul (by positivity) (by exact_mod_cast (Finset.prod_pos h8pn_pos_all).ne'),
          Real.log_pow, Real.log_pow] at h
        rw [Real.log_div (by norm_num) (by norm_num)]
        linarith
      rw [hprod_num, hprod_den, Nat.cast_mul, Nat.cast_mul,
        Real.log_mul (by exact_mod_cast (Finset.prod_pos hp_pos_all).ne')
          (by exact_mod_cast (Finset.prod_pos (fun p hp => mul_pos (by norm_num) (hp_pos_all p hp))).ne'),
        Real.log_mul (by exact_mod_cast (Finset.prod_pos hpn_pos_all).ne')
          (by exact_mod_cast (Finset.prod_pos h8pn_pos_all).ne')]
      linarith
    -- Parity-spaced lower bound on prod_{p in Q} (p - n)
    have hpar_lb : (m : ℝ) * Real.log (2 * (m : ℝ)) - (m : ℝ) ≤
        Real.log ((∏ p ∈ Q, (p - n) : ℕ) : ℝ) := by
      set S' := Q.image (fun p => p - n)
      have hinj : Set.InjOn (fun p => p - n) (Q : Set ℕ) := by
        intro p hp q hq heq
        simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_Ico] at hp hq
        dsimp only at heq
        omega
      have hcard : S'.card = m := Finset.card_image_of_injOn hinj
      have hprod_eq : ∏ p ∈ Q, (p - n) = ∏ a ∈ S', a := by
        rw [Finset.prod_image hinj]
      have hodd_le : ∏ i ∈ Finset.range m, (2 * i + 1) ≤ ∏ p ∈ Q, (p - n) := by
        rw [hprod_eq, ← hcard]
        apply prod_odd_le_of_same_parity
        · intro a ha
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp; omega
        · intro a ha b hb
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
          simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp hq
          have hp_odd : p % 2 = 1 := by
            have := prime_mod_six_of_gt_three hp.2 (by omega); omega
          have hq_odd : q % 2 = 1 := by
            have := prime_mod_six_of_gt_three hq.2 (by omega); omega
          omega
      have hfac_eq := prod_odd_mul_two_pow_fac m
      have hlog_odd : Real.log ((2 * m).factorial : ℝ) - (m : ℝ) * Real.log 2 -
          Real.log (m.factorial : ℝ) ≤ Real.log ((∏ p ∈ Q, (p - n) : ℕ) : ℝ) := by
        have hpos_odd : 0 < ∏ i ∈ Finset.range m, (2 * i + 1) :=
          Finset.prod_pos (fun i _ => by omega)
        have hle := Real.log_le_log (Nat.cast_pos.mpr hpos_odd) (Nat.cast_le.mpr hodd_le)
        have heq_log : Real.log ((2 * m).factorial : ℝ) =
            Real.log ((∏ i ∈ Finset.range m, (2 * i + 1) : ℕ) : ℝ) +
              (m : ℝ) * Real.log 2 + Real.log (m.factorial : ℝ) := by
          rw [← hfac_eq, Nat.cast_mul, Nat.cast_mul,
            Real.log_mul (by exact_mod_cast hpos_odd.ne') (by positivity),
            Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos m).ne'),
            Nat.cast_pow, Real.log_pow]
          norm_num; ring
        linarith
      have hst2m := log_factorial_lower (2 * m) (by omega)
      have hstm := log_factorial_upper m hm_pos
      have hm_r_pos : (0 : ℝ) < m := by positivity
      have hl2m : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
        push_cast; rw [Real.log_mul (by norm_num) hm_r_pos.ne']
      push_cast at hst2m
      rw [Real.log_mul (by norm_num) hm_r_pos.ne'] at hst2m ⊢
      have hlog2 := log_two_bounds.1
      linarith
    -- Combine and use monotonicity of x * (log(n/x) + 1 + log(8/7))
    have hm_r_pos : (0 : ℝ) < m := by positivity
    set m_ub : ℝ := (13863 / 10000 : ℝ) * (n : ℝ) / Real.log (n : ℝ)
    have hm_ub_pos : 0 < m_ub := by positivity
    have hm_ub_le_n : m_ub ≤ (n : ℝ) := by
      dsimp [m_ub]
      rw [div_le_iff₀ hL_pos]
      nlinarith
    have hmid_at_m :
        (m : ℝ) * Real.log (2 * (n : ℝ)) - ((m : ℝ) * Real.log (2 * (m : ℝ)) - (m : ℝ)) +
          (m : ℝ) * Real.log (8 / 7) =
        (m : ℝ) * (Real.log ((n : ℝ) / (m : ℝ)) + (1 + Real.log (8 / 7))) := by
      rw [Real.log_mul (by norm_num) hn_pos.ne', Real.log_mul (by norm_num) hm_r_pos.ne',
        Real.log_div hn_pos.ne' hm_r_pos.ne']
      ring
    have hmono := x_log_div_mono hn_pos (c := 1 + Real.log (8 / 7)) (by linarith [log_8_7_bounds.1])
      ⟨hm_r_pos, hm_ub.trans hm_ub_le_n⟩ ⟨hm_ub_pos, hm_ub_le_n⟩ hm_ub
    -- Bound m_ub * (log(n / m_ub) + 1 + log(8/7)) linearly using log(L/5) <= L/5 - 1
    have hrat_eq : (n : ℝ) / m_ub = Real.log (n : ℝ) / (13863 / 10000 : ℝ) := by
      dsimp [m_ub]
      field_simp [hn_pos.ne', hL_pos.ne']
    have hlog_rat : Real.log ((n : ℝ) / m_ub) ≤ Real.log (n : ℝ) / 5 + 1300 / 1000 - 1 := by
      rw [hrat_eq]
      have hdecomp : Real.log (n : ℝ) / (13863 / 10000 : ℝ) =
          (Real.log (n : ℝ) / 5) * (50000 / 13863 : ℝ) := by ring
      rw [hdecomp, Real.log_mul (by positivity) (by norm_num)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 5))
      have h2 : Real.log (50000 / 13863 : ℝ) ≤ 1300 / 1000 := by
        have hcmp : (50000 / 13863 : ℝ) ≤ 11 / 3 := by norm_num
        have hle := Real.log_le_log (by norm_num) hcmp
        have h113 : Real.log (11 / 3 : ℝ) = Real.log 11 - Real.log 3 :=
          Real.log_div (by norm_num) (by norm_num)
        rw [h113] at hle
        have h11 := log_eleven_bounds.2
        have h3 := log_three_bounds.1
        linarith
      linarith
    have h87 := log_8_7_bounds.2
    have hfinal : m_ub * (Real.log ((n : ℝ) / m_ub) + (1 + Real.log (8 / 7))) ≤
        (2773 / 10000 : ℝ) * (n : ℝ) + (1990 / 1000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        Real.log ((n : ℝ) / m_ub) + (1 + Real.log (8 / 7)) ≤
        Real.log (n : ℝ) / 5 + 1434 / 1000) hm_ub_pos.le
      have hsimp : m_ub * (Real.log (n : ℝ) / 5 + 1434 / 1000) =
          (13863 / 50000 : ℝ) * (n : ℝ) + (13863 * 1434 / 10000000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
        dsimp [m_ub]
        field_simp [hL_pos.ne']
        ring
      have h1 : (13863 / 50000 : ℝ) * (n : ℝ) ≤ (2773 / 10000 : ℝ) * (n : ℝ) := by nlinarith
      have h2 : (13863 * 1434 / 10000000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) ≤
          (1990 / 1000 : ℝ) * (n : ℝ) / Real.log (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hL_pos.le
        nlinarith
      linarith
    linarith

private lemma H1_large_pref_lb {n : ℕ} (hn : 200 ≤ n) :
    let N := n.factorial
    let W := primorial n
    let Pref := (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W)
    N ^ 2 ≤ 9 * n ^ 2 * W * Pref := by
  dsimp only
  set N := n.factorial
  set W := primorial n
  set Pref := (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn200 : (200 : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge : (52968 / 10000 : ℝ) ≤ L := by
    have h200 : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    have hl200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hle : Real.log 200 ≤ L := Real.log_le_log (by norm_num) hn200
    have h2 := log_two_bounds.1
    have h5 := log_five_bounds.1
    linarith only [hl200, hle, h2, h5]
  have hlogN_lb := log_factorial_lower n (by omega)
  have hlogW_ub := log_primorial_le n
  have hN_pos : 0 < N := Nat.factorial_pos n
  have hW_pos : 0 < W := primorial_pos n
  have hNW : 10000 * n * W ≤ N := by
    have hlog : Real.log ((10000 * n * W : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      push_cast
      rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr hW_pos).ne',
        Real.log_mul (by norm_num) hn_pos.ne']
      have h10000 : Real.log 10000 = 4 * Real.log 2 + 4 * Real.log 5 := by
        have : (10000 : ℝ) = 2 ^ 4 * 5 ^ 4 := by norm_num
        rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
      rw [h10000]
      have h2 := log_two_bounds.2
      have h5 := log_five_bounds.2
      have hnL : (52968 / 10000 : ℝ) * ((n : ℝ) - 1 / 2) ≤ ((n : ℝ) - 1 / 2) * L := by
        nlinarith only [hL_ge, hn200]
      linarith only [hlogN_lb, hlogW_ub, h2, h5, hnL, hn200]
    have hr : ((10000 * n * W : ℕ) : ℝ) ≤ (N : ℝ) := by
      by_contra hlt; push Not at hlt
      have := Real.log_lt_log (Nat.cast_pos.mpr hN_pos) hlt
      linarith only [hlog, this]
    exact_mod_cast hr
  set q := N / W
  have hq_ge : 10000 * n ≤ q := (Nat.le_div_iff_mul_le hW_pos).mpr (by linarith)
  have hN_lt : N < (q + 1) * W := by
    have h1 : W * q + N % W = N := Nat.div_add_mod N W
    have h2 : N % W < W := Nat.mod_lt N hW_pos
    nlinarith only [h1, h2]
  have hterm1 : 10 * N ≤ 41 * (N / 2 / W - ((N / 4 + 2) / W + 1)) * W := by
    have hdiv2 : N / 2 / W = q / 2 := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    have hdiv4 : (N / 4 + 2) / W ≤ q / 4 + 3 := by
      rw [Nat.div_le_iff_le_mul_add_pred hW_pos]
      have h1 : N / 4 ≤ (q + 1) * W / 4 := Nat.div_le_div_right hN_lt.le
      have h2 : (q + 1) * W / 4 ≤ (q / 4 + 1) * W := by
        rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
        have : q + 1 ≤ 4 * (q / 4 + 1) := by omega
        nlinarith only [this, hW_pos]
      nlinarith only [h1, h2, hW_pos]
    rw [hdiv2]
    have hsub_ge : q / 2 - (q / 4 + 4) ≤ q / 2 - ((N / 4 + 2) / W + 1) := by omega
    have hq41 : 10 * (q + 1) ≤ 41 * (q / 2 - (q / 4 + 4)) := by omega
    have h1 : 10 * (q + 1) * W ≤ 41 * (q / 2 - ((N / 4 + 2) / W + 1)) * W := by
      have := Nat.mul_le_mul_right W (hq41.trans (Nat.mul_le_mul_left 41 hsub_ge))
      linarith only [this]
    nlinarith only [h1, hN_lt]
  have hterm2 : 100 * N ≤ 201 * (N / (2 * n) / W) * n * W := by
    have hdiv2n : N / (2 * n) / W = q / (2 * n) := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hdiv2n]
    set r := q / (2 * n)
    have hr_ge : 5000 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hq_lt : q < (r + 1) * (2 * n) := by
      have h1 : 2 * n * r + q % (2 * n) = q := Nat.div_add_mod q (2 * n)
      have h2 : q % (2 * n) < 2 * n := Nat.mod_lt q (by omega : 0 < 2 * n)
      nlinarith only [h1, h2]
    have hN_le : N ≤ (r + 1) * (2 * n) * W := by
      have h1 : q + 1 ≤ (r + 1) * (2 * n) := hq_lt
      nlinarith only [h1, hN_lt, hW_pos]
    have hr201 : 100 * ((r + 1) * 2) ≤ 201 * r := by omega
    calc 100 * N ≤ 100 * ((r + 1) * (2 * n) * W) := Nat.mul_le_mul_left 100 hN_le
      _ = 100 * ((r + 1) * 2) * (n * W) := by ring
      _ ≤ (201 * r) * (n * W) := Nat.mul_le_mul_right (n * W) hr201
      _ = 201 * r * n * W := by ring
  have hterm3 : W ≤ n * W.totient := primorial_totient_ge n (by omega)
  have hmul : (10 * N) * (100 * N) * W ≤
      (41 * (N / 2 / W - ((N / 4 + 2) / W + 1)) * W) *
        (201 * (N / (2 * n) / W) * n * W) * (n * W.totient) :=
    Nat.mul_le_mul (Nat.mul_le_mul hterm1 hterm2) hterm3
  have hsimp : 1000 * (N ^ 2 * W) ≤ 8241 * (n ^ 2 * W * Pref * W) := by
    dsimp [Pref]; linarith only [hmul]
  have h9000 : 8241 * (n ^ 2 * W * Pref * W) ≤ 9000 * (n ^ 2 * W * Pref * W) :=
    Nat.mul_le_mul_right _ (by norm_num)
  have h1000 : 1000 * (N ^ 2 * W) ≤ 1000 * (9 * n ^ 2 * W * Pref * W) := by
    linarith only [hsimp, h9000]
  have hcancel1 : N ^ 2 * W ≤ 9 * n ^ 2 * W * Pref * W :=
    Nat.le_of_mul_le_mul_left h1000 (by norm_num)
  exact Nat.le_of_mul_le_mul_right hcancel1 hW_pos

private lemma H1_large_tail_lin {n Y : ℕ} (hn : 200 ≤ n) (h2n_le_Y : 2 * n ≤ Y)
    (hlogY_le : 3 * Real.log (Y : ℝ) ≤ Real.log (n.factorial : ℝ)) :
    Real.log ((∏ p ∈ (Finset.Ico (2 * n + 1) (Y + 1)).filter Nat.Prime, (8 * p ^ 2) : ℕ) : ℝ) -
      Real.log ((∏ p ∈ (Finset.Ico (2 * n + 1) (Y + 1)).filter Nat.Prime, ((p - n) * (8 * p - n)) : ℕ) : ℝ) ≤
    (9 / 8 : ℝ) * (n : ℝ) * (Real.log (n : ℝ) - 10983 / 10000 + 24 / 100) +
      (175 / 1000 : ℝ) * (n : ℝ) := by
  set M := 2 * n
  set L : ℝ := Real.log (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn200 : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hL_ge : (52968 / 10000 : ℝ) ≤ L := by
    have h200 : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    have hl200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hle : Real.log 200 ≤ L := Real.log_le_log (by norm_num) hn200
    have h2 := log_two_bounds.1
    have h5 := log_five_bounds.1
    linarith only [hl200, hle, h2, h5]
  have hlogN_ub := log_factorial_upper n (by omega)
  have hD_eff : ∀ k, M ≤ k → k ≤ Y →
      S k - S M ≤ Real.log (k : ℝ) - Real.log (M : ℝ) +
        (134 / 100 + (Real.log (M : ℝ) / 2 + 18) / (M : ℝ)) := by
    intro k hk _
    have := S_sub_le_analytic (M := M) (t := k) (by omega) hk
    linarith only [this]
  have htail := log_tail_prod_le (n := n) (M := M) (Y := Y) (by omega) (by omega) le_rfl h2n_le_Y
    (134 / 100 + (Real.log (M : ℝ) / 2 + 18) / (M : ℝ))
    (by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity)
    hD_eff
  have hlogM_eq : Real.log (M : ℝ) = L + Real.log 2 := by
    have : (M : ℝ) = 2 * (n : ℝ) := by push_cast [M]; ring
    rw [this, Real.log_mul (by norm_num) hn_pos.ne']
    ring
  have hlogM_ge : (5989 / 1000 : ℝ) ≤ Real.log (M : ℝ) := by
    rw [hlogM_eq]; linarith only [hL_ge, log_two_bounds.1]
  have hlogY_simple : Real.log (Y : ℝ) ≤ (n : ℝ) / 3 * L := by
    have hLn : L ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    have h1 : (1 / 2 : ℝ) * L + 1 ≤ (n : ℝ) := by linarith only [hLn, hn200]
    linarith only [hlogY_le, hlogN_ub, h1]
  have hlog_ratio : Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ)) ≤ L - 10983 / 10000 := by
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have hle1 : Real.log (Y : ℝ) / Real.log (M : ℝ) ≤ (n : ℝ) / 3 := by
      rw [div_le_iff₀ (by linarith only [hlogM_ge] : 0 < Real.log (M : ℝ))]
      have hLM : L ≤ Real.log (M : ℝ) := by rw [hlogM_eq]; linarith only [log_two_bounds.1]
      exact hlogY_simple.trans (mul_le_mul_of_nonneg_left hLM (by positivity))
    calc Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ))
        ≤ Real.log ((n : ℝ) / 3) := Real.log_le_log (div_pos hlogY_pos (by linarith only [hlogM_ge])) hle1
      _ = L - Real.log 3 := Real.log_div hn_pos.ne' (by norm_num)
      _ ≤ L - 10983 / 10000 := by linarith only [log_three_bounds.1]
  have hD_ub : (134 / 100 + (Real.log (M : ℝ) / 2 + 18) / (M : ℝ) + 1 / (M : ℝ)) / Real.log (M : ℝ) ≤
      24 / 100 := by
    have hM400 : (400 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 400 ≤ M)
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith only [hM400]
    have hlogM_lin : Real.log (M : ℝ) ≤ Real.log 400 + (M : ℝ) / 400 - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hMpos (by norm_num : (0 : ℝ) < 400))
      rw [Real.log_div hMpos.ne' (by norm_num)] at h
      linarith only [h]
    have hlog400 : Real.log 400 ≤ 6 := by
      have : (400 : ℝ) = 2 ^ 4 * 5 ^ 2 := by norm_num
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h2 := log_two_bounds.2
      have h5 := log_five_bounds.2
      norm_num; linarith only [h2, h5]
    have hnum_le : (Real.log (M : ℝ) / 2 + 18) / (M : ℝ) + 1 / (M : ℝ) ≤ 6 / 100 := by
      rw [← add_div, div_le_iff₀ hMpos]
      linarith only [hlogM_lin, hlog400, hM400]
    rw [div_le_iff₀ (by linarith only [hlogM_ge] : 0 < Real.log (M : ℝ))]
    linarith only [hnum_le, hlogM_ge]
  have hquad_ub :
      (1 / (2 * (1 - (n : ℝ) / (M : ℝ))) + 1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ))))) *
        (n : ℝ) ^ 2 / (3 * ((M : ℝ) - 6)) ≤ (175 / 1000 : ℝ) * (n : ℝ) := by
    have hM2n : (M : ℝ) = 2 * (n : ℝ) := by push_cast [M]; ring
    have hc : 1 / (2 * (1 - (n : ℝ) / (M : ℝ))) + 1 / (128 * (1 - (n : ℝ) / (8 * (M : ℝ)))) =
        1 + 1 / 120 := by
      rw [hM2n]
      field_simp [hn_pos.ne']
      ring
    rw [hc, hM2n, div_le_iff₀ (by linarith only [hn200] : (0 : ℝ) < 3 * (2 * (n : ℝ) - 6))]
    nlinarith only [hn200]
  have hmul : (9 / 8 : ℝ) * (n : ℝ) *
      (Real.log (Real.log (Y : ℝ) / Real.log (M : ℝ)) +
        (134 / 100 + (Real.log (M : ℝ) / 2 + 18) / (M : ℝ) + 1 / (M : ℝ)) / Real.log (M : ℝ)) ≤
      (9 / 8 : ℝ) * (n : ℝ) * (L - 10983 / 10000 + 24 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog_ratio, hD_ub]) (by positivity)
  linarith only [htail, hmul, hquad_ub]

private lemma H1_large (n : ℕ) (hn : 200 ≤ n) :
    let N := n.factorial
    let W := ∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q
    let Y := Nat.nthRoot 3 N
    let P := (Finset.Ico (n + 1) (Y + 1)).filter Nat.Prime
    let K := n ^ 2 * (3 ^ n + Y)
    K * (∏ p ∈ P, 8 * p ^ 2) ≤
      (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W) *
        ∏ p ∈ P, (p - n) * (8 * p - n) := by
  dsimp only
  set N := n.factorial
  set W := primorial n
  set Y := Nat.nthRoot 3 N
  set P := (Finset.Ico (n + 1) (Y + 1)).filter Nat.Prime
  set K := n ^ 2 * (3 ^ n + Y)
  have hW_eq : (∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q) = W := rfl
  rw [hW_eq]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn200 : (200 : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℝ := Real.log (n : ℝ)
  have hL_ge : (52968 / 10000 : ℝ) ≤ L := by
    have h200 : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    have hl200 : Real.log 200 = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    have hle : Real.log 200 ≤ L := Real.log_le_log (by norm_num) hn200
    have h2 := log_two_bounds.1
    have h5 := log_five_bounds.1
    linarith only [hl200, hle, h2, h5]
  have hL_pos : 0 < L := by linarith only [hL_ge]
  have hlogN_lb := log_factorial_lower n (by omega)
  have hlogW_ub := log_primorial_le n
  have hN_pos : 0 < N := Nat.factorial_pos n
  have hW_pos : 0 < W := primorial_pos n
  have h3n_le_Y : 3 ^ n ≤ Y := by
    rw [Nat.le_nthRoot_iff (by norm_num)]
    have hpow : (3 ^ n) ^ 3 = 27 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow]
    have hlog : Real.log ((27 ^ n : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h27 : Real.log 27 = 3 * Real.log 3 := by
        have : (27 : ℝ) = 3 ^ 3 := by norm_num
        rw [this, Real.log_pow]; norm_num
      rw [h27]
      have h3 := log_three_bounds.2
      have hnL : (52968 / 10000 : ℝ) * (n : ℝ) ≤ (n : ℝ) * L := by nlinarith only [hL_ge, hn200]
      nlinarith only [hlogN_lb, h3, hnL, hL_ge, hn200]
    have hr : ((27 ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by
      by_contra hlt; push Not at hlt
      have := Real.log_lt_log (Nat.cast_pos.mpr hN_pos) hlt
      linarith only [hlog, this]
    exact_mod_cast hr
  have h2n_le_Y : 2 * n ≤ Y := by
    have h2n_le_3n : 2 * n ≤ 3 ^ n := by
      clear * -
      induction n with
      | zero => simp
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · norm_num
        · rw [pow_succ]; omega
    exact h2n_le_3n.trans h3n_le_Y
  have hY_pos : 0 < Y := by omega
  have hK_le : K ≤ 2 * n ^ 2 * Y := by dsimp [K]; nlinarith only [h3n_le_Y]
  set Pref := (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W)
  have hPref_lb : N ^ 2 ≤ 9 * n ^ 2 * W * Pref := H1_large_pref_lb hn
  have hPref_pos : 0 < Pref := by
    by_contra h0
    have hPref0 : Pref = 0 := by omega
    rw [hPref0, mul_zero] at hPref_lb
    have : 0 < N ^ 2 := pow_pos hN_pos 2
    omega
  have hY3_le : Y ^ 3 ≤ N := (Nat.pow_nthRoot_le_iff (n := 3) (a := N)).mpr (Or.inl (by norm_num))
  have hlogY_le : 3 * Real.log (Y : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hY_pos 3)) (Nat.cast_le.mpr hY3_le)
    rw [Nat.cast_pow, Real.log_pow] at h
    norm_num at h; exact h
  have hK_pos : 0 < K := mul_pos (pow_pos (by omega) 2) (by positivity)
  have hlog_pref_K :
      (5 / 3 : ℝ) * Real.log (N : ℝ) - Real.log 18 - 4 * L - Real.log (W : ℝ) ≤
        Real.log (Pref : ℝ) - Real.log (K : ℝ) := by
    have hKN : K * N ^ 2 ≤ 18 * n ^ 4 * W * Y * Pref := by
      calc K * N ^ 2 ≤ (2 * n ^ 2 * Y) * (9 * n ^ 2 * W * Pref) :=
            Nat.mul_le_mul hK_le hPref_lb
        _ = 18 * n ^ 4 * W * Y * Pref := by ring
    have hlog := Real.log_le_log
      (Nat.cast_pos.mpr (mul_pos hK_pos (pow_pos hN_pos 2)))
      (Nat.cast_le.mpr hKN)
    have hlog_lhs : Real.log ((K * N ^ 2 : ℕ) : ℝ) = Real.log (K : ℝ) + 2 * Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (Nat.cast_pos.mpr hK_pos).ne' (by positivity), Real.log_pow]
      norm_num
    have hlog_rhs : Real.log ((18 * n ^ 4 * W * Y * Pref : ℕ) : ℝ) =
        Real.log 18 + 4 * L + Real.log (W : ℝ) + Real.log (Y : ℝ) + Real.log (Pref : ℝ) := by
      have h18n : (0 : ℝ) < ((18 * n ^ 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      rw [Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_pos.mpr hPref_pos).ne',
        Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_pos.mpr hY_pos).ne',
        Nat.cast_mul, Real.log_mul h18n.ne' (Nat.cast_pos.mpr hW_pos).ne',
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num; rfl
    rw [hlog_lhs, hlog_rhs] at hlog
    linarith only [hlog, hlogY_le]
  set Q := (Finset.Ico (n + 1) (2 * n + 1)).filter Nat.Prime
  set T := (Finset.Ico (2 * n + 1) (Y + 1)).filter Nat.Prime
  have hP_union : P = Q ∪ T := by
    ext p
    simp only [P, Q, T, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hM : p < 2 * n + 1
      · exact Or.inl ⟨⟨h1, hM⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hQT_disj : Disjoint Q T := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Q, T, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    omega
  have hmid := mid_prod_bound hn
  have htail_lin := H1_large_tail_lin hn h2n_le_Y hlogY_le
  have hlog18 : Real.log 18 ≤ 29 / 10 := by
    have : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2 := log_two_bounds.2
    have h3 := log_three_bounds.2
    norm_num; linarith only [h2, h3]
  have hL_lin : L ≤ 53 / 10 + (n : ℝ) / 200 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 200))
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h
    have h200 : Real.log 200 ≤ 53 / 10 := by
      have : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
      rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h2 := log_two_bounds.2
      have h5 := log_five_bounds.2
      norm_num; linarith only [h2, h5]
    linarith only [h, h200]
  have hmid_div : (1990 / 1000 : ℝ) * (n : ℝ) / L ≤ (376 / 1000 : ℝ) * (n : ℝ) := by
    rw [div_le_iff₀ hL_pos]
    nlinarith only [hL_ge, hn200]
  have hfinal_arith :
      ((2773 / 10000 : ℝ) * (n : ℝ) + (376 / 1000 : ℝ) * (n : ℝ)) +
        ((9 / 8 : ℝ) * (n : ℝ) * (L - 10983 / 10000 + 24 / 100) + (175 / 1000 : ℝ) * (n : ℝ)) ≤
      (5 / 3 : ℝ) * (((n : ℝ) + 1 / 2) * L - (n : ℝ) + 11 / 12) -
        (29 / 10 : ℝ) - 4 * L - (n : ℝ) * (116316 / 100000) := by
    have hnL : (52968 / 10000 : ℝ) * (n : ℝ) ≤ (n : ℝ) * L := by nlinarith only [hL_ge, hn200]
    linarith only [hnL, hL_lin, hn200]
  have htotal_log :
      Real.log ((∏ p ∈ P, (8 * p ^ 2) : ℕ) : ℝ) -
        Real.log ((∏ p ∈ P, ((p - n) * (8 * p - n)) : ℕ) : ℝ) ≤
      Real.log (Pref : ℝ) - Real.log (K : ℝ) := by
    have hP_num : ∏ p ∈ P, (8 * p ^ 2) = (∏ p ∈ Q, (8 * p ^ 2)) * ∏ p ∈ T, (8 * p ^ 2) := by
      rw [hP_union, Finset.prod_union hQT_disj]
    have hP_den : ∏ p ∈ P, ((p - n) * (8 * p - n)) =
        (∏ p ∈ Q, ((p - n) * (8 * p - n))) * ∏ p ∈ T, ((p - n) * (8 * p - n)) := by
      rw [hP_union, Finset.prod_union hQT_disj]
    have hQ_num_pos : 0 < ∏ p ∈ Q, (8 * p ^ 2) :=
      Finset.prod_pos (fun p hp => by
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by norm_num) (pow_pos (by omega) 2))
    have hT_num_pos : 0 < ∏ p ∈ T, (8 * p ^ 2) :=
      Finset.prod_pos (fun p hp => by
        simp only [T, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by norm_num) (pow_pos (by omega) 2))
    have hQ_den_pos : 0 < ∏ p ∈ Q, ((p - n) * (8 * p - n)) :=
      Finset.prod_pos (fun p hp => by
        simp only [Q, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by omega) (by omega))
    have hT_den_pos : 0 < ∏ p ∈ T, ((p - n) * (8 * p - n)) :=
      Finset.prod_pos (fun p hp => by
        simp only [T, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by omega) (by omega))
    rw [hP_num, hP_den, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.mpr hQ_num_pos).ne' (Nat.cast_pos.mpr hT_num_pos).ne',
      Real.log_mul (Nat.cast_pos.mpr hQ_den_pos).ne' (Nat.cast_pos.mpr hT_den_pos).ne']
    linarith only [hmid, hmid_div, htail_lin, hfinal_arith, hlogN_lb, hlogW_ub, hlog18, hlog_pref_K]
  have hP_num_pos : 0 < ∏ p ∈ P, (8 * p ^ 2) :=
    Finset.prod_pos (fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
      exact mul_pos (by norm_num) (pow_pos (by omega) 2))
  have hP_den_pos : 0 < ∏ p ∈ P, ((p - n) * (8 * p - n)) :=
    Finset.prod_pos (fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_Ico] at hp
      exact mul_pos (by omega) (by omega))
  have hlog_final :
      Real.log ((K * ∏ p ∈ P, (8 * p ^ 2) : ℕ) : ℝ) ≤
        Real.log ((Pref * ∏ p ∈ P, ((p - n) * (8 * p - n)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul K, Nat.cast_mul Pref,
      Real.log_mul (Nat.cast_pos.mpr hK_pos).ne' (Nat.cast_pos.mpr hP_num_pos).ne',
      Real.log_mul (Nat.cast_pos.mpr hPref_pos).ne' (Nat.cast_pos.mpr hP_den_pos).ne']
    linarith only [htotal_log]
  have hr_final : ((K * ∏ p ∈ P, (8 * p ^ 2) : ℕ) : ℝ) ≤
      ((Pref * ∏ p ∈ P, ((p - n) * (8 * p - n)) : ℕ) : ℝ) := by
    by_contra hlt; push Not at hlt
    have := Real.log_lt_log (Nat.cast_pos.mpr (mul_pos hPref_pos hP_den_pos)) hlt
    linarith only [hlog_final, this]
  exact_mod_cast hr_final

/-! Section 6: Hybrid proof for 28 <= n <= 199 using M = 1000 (Part B) -/

private lemma S_1000_ge : (56016 / 10000 : ℝ) ≤ S 1000 := by
  have hpow : ∀ x ∈ primes1000PA, 2 ^ x.2 ≤ x.1 ^ 100 := by decide +kernel
  have hsum_q : 808380000 ≤ (primes1000PA.map (fun x => (1000000 * x.2) / x.1)).sum := by
    decide +kernel
  have hS_eq : S 1000 = (primes1000PA.map (fun x => Real.log (x.1 : ℝ) / (x.1 : ℝ))).sum := by
    unfold S
    rw [← primes1000_toFinset, List.sum_toFinset _ primes1000_nodup]
    simp [primes1000, List.map_map, Function.comp_def]
  rw [hS_eq]
  have hlist_ge : ∀ l : List (ℕ × ℕ),
      (∀ x ∈ l, 0 < x.1 ∧ 2 ^ x.2 ≤ x.1 ^ 100) →
      (((l.map (fun x => (1000000 * x.2) / x.1)).sum : ℕ) : ℝ) / 100000000 * Real.log 2 ≤
        (l.map (fun x => Real.log (x.1 : ℝ) / (x.1 : ℝ))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hx := hl x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
      have hx_pos : (0 : ℝ) < x.1 := by exact_mod_cast hx.1
      have hlog_x : (x.2 : ℝ) * Real.log 2 ≤ 100 * Real.log (x.1 : ℝ) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by norm_num) x.2))
          (Nat.cast_le.mpr hx.2)
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at h
        norm_num at h; exact h
      have hq_le : (((1000000 * x.2) / x.1 : ℕ) : ℝ) ≤ 1000000 * (x.2 : ℝ) / (x.1 : ℝ) := by
        have h := Nat.cast_div_le (m := 1000000 * x.2) (n := x.1) (α := ℝ)
        rw [Nat.cast_mul, Nat.cast_ofNat] at h
        exact h
      have hlog2_pos : 0 ≤ Real.log 2 := by linarith only [log_two_bounds.1]
      have hterm : (((1000000 * x.2) / x.1 : ℕ) : ℝ) / 100000000 * Real.log 2 ≤
          Real.log (x.1 : ℝ) / (x.1 : ℝ) := by
        have hmul1 : (((1000000 * x.2) / x.1 : ℕ) : ℝ) / 100000000 * Real.log 2 ≤
            (1000000 * (x.2 : ℝ) / (x.1 : ℝ)) / 100000000 * Real.log 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq_le (by norm_num)) hlog2_pos
        calc (((1000000 * x.2) / x.1 : ℕ) : ℝ) / 100000000 * Real.log 2
            ≤ (1000000 * (x.2 : ℝ) / (x.1 : ℝ)) / 100000000 * Real.log 2 := hmul1
          _ = ((x.2 : ℝ) * Real.log 2) / (100 * (x.1 : ℝ)) := by ring
          _ ≤ (100 * Real.log (x.1 : ℝ)) / (100 * (x.1 : ℝ)) :=
              div_le_div_of_nonneg_right hlog_x (mul_nonneg (by norm_num) hx_pos.le)
          _ = Real.log (x.1 : ℝ) / (x.1 : ℝ) :=
              mul_div_mul_left (Real.log (x.1 : ℝ)) (x.1 : ℝ) (by norm_num)
      rw [add_div, add_mul]
      exact add_le_add hterm hxs
  have hpos_all : ∀ x ∈ primes1000PA, 0 < x.1 ∧ 2 ^ x.2 ≤ x.1 ^ 100 := by
    intro x hx
    refine ⟨?_, hpow x hx⟩
    have hmem : x.1 ∈ primes1000 := List.mem_map.mpr ⟨x, hx, rfl⟩
    exact (mem_primes1000_iff.mp hmem).2.pos
  have h1 := hlist_ge primes1000PA hpos_all
  have hsum_r : (808380000 : ℝ) ≤
      (((primes1000PA.map (fun x => (1000000 * x.2) / x.1)).sum : ℕ) : ℝ) :=
    Nat.cast_le.mpr hsum_q
  have h2 := log_two_bounds.1
  nlinarith only [h1, hsum_r, h2]

private lemma S_sub_S1000_le {k : ℕ} (hk : 1000 ≤ k) :
    S k - S 1000 ≤ Real.log (k : ℝ) - Real.log (1000 : ℝ) + 828 / 1000 := by
  have hu := S_upper k (by omega)
  have hl := S_1000_ge
  have herr := err_term_anti (M := (1000 : ℝ)) (t := (k : ℝ)) (by norm_num) (by exact_mod_cast hk)
  have h1000 := log_1000_bounds
  linarith

private def smallDList : List ℕ := [
  86, 90, 93, 96, 100, 103, 105, 108, 111, 114, 116, 119, 122, 124, 126, 128,
  130, 133, 135, 137, 139, 141, 143, 144, 146, 148, 150, 152, 153, 155, 157, 158,
  160, 162, 163, 164, 166, 168, 169, 170, 172, 173, 174, 176, 177, 178, 180, 181,
  182, 183, 184, 186, 187, 188, 189, 190, 191, 192, 194, 194, 196, 197, 198, 199,
  200, 201, 202, 203, 204, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 213,
  214, 215, 216, 217, 218, 218, 219, 220, 221, 222, 222, 223, 224, 225, 225, 226,
  227, 228, 228, 229, 230, 230, 231, 232, 232, 233, 234, 234, 235, 236, 236, 237,
  238, 238, 239, 240, 240, 241, 242, 242, 243, 243, 244, 245, 245, 246, 246, 247,
  247, 248, 249, 249, 250, 250, 251, 251, 252, 252, 253, 254, 254, 255, 255, 256,
  256, 257, 257, 258, 258, 259, 259, 260, 260, 261, 261, 262, 262, 263, 263, 264,
  264, 265, 265, 265, 266, 266, 267, 267, 268, 268, 269, 269
]

private def icbrtFast (n : ℕ) : ℕ :=
  if n == 0 then 0
  else
    let rec loop (x fuel : ℕ) : ℕ :=
      match fuel with
      | 0 => x
      | f + 1 =>
        let y := (2 * x + n / (x * x)) / 3
        if y ≥ x then x else loop y f
    loop (1 <<< ((Nat.log2 n + 3) / 3)) 40

private def listProdNum (n : ℕ) : ℕ :=
  (primes1000.filter (· > n)).foldl (fun acc p => acc * (8 * p * p)) 1

private def listProdDen (n : ℕ) : ℕ :=
  (primes1000.filter (· > n)).foldl (fun acc p => acc * ((p - n) * (8 * p - n))) 1

private def computeE (n d : ℕ) : ℕ :=
  let lhs := 9 * n * (200 * d + 1733) * (1000 - n) + 8 * 2461 * n * n
  let den := 80000 * (1000 - n)
  (lhs + den - 1) / den

private def checkOneSmall (n fac w phiW d : ℕ) : Bool :=
  let y := icbrtFast fac
  let c := Nat.log2 fac + 1
  let e := computeE n d
  let k := n * n * (3 ^ n + y)
  let pref := (fac / 2 / w - ((fac / 4 + 2) / w + 1)) * phiW * (fac / (2 * n) / w)
  (1000 ≤ y) &&
  (y * y * y ≤ fac) &&
  (fac < (y + 1) * (y + 1) * (y + 1)) &&
  (fac ≤ 2 ^ c) &&
  ((c * 6932) ^ 50 ≤ (3 * 69059) ^ 50 * 2 ^ d) &&
  (9 * n * (200 * d + 1733) * (1000 - n) + 8 * 2461 * n * n ≤ 80000 * (1000 - n) * e) &&
  (k * listProdNum n * 2 ^ e ≤ pref * listProdDen n)

private def checkAllSmallLoop (n fac w phiW : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    let fac' := fac * n
    let isP := isPrimeFast n
    let w' := if isP then w * n else w
    let phiW' := if isP then phiW * (n - 1) else phiW
    if checkOneSmall n fac' w' phiW' d then
      checkAllSmallLoop (n + 1) fac' w' phiW' ds
    else false

private def fac27 : ℕ := Nat.factorial 27
private def w27 : ℕ := (primes1000.filter (· ≤ 27)).foldl (· * ·) 1
private def phiW27 : ℕ := (primes1000.filter (· ≤ 27)).foldl (fun acc p => acc * (p - 1)) 1

private lemma checkAllSmall_ok : checkAllSmallLoop 28 fac27 w27 phiW27 smallDList = true := by
  decide +kernel

private lemma foldl_mul_eq_prod (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc p => acc * f p) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
    ring

private lemma listProdNum_eq (n : ℕ) (_hn : n ≤ 1000) :
    listProdNum n = ∏ p ∈ (Finset.Ico (n + 1) 1001).filter Nat.Prime, (8 * p ^ 2) := by
  unfold listProdNum
  rw [foldl_mul_eq_prod, one_mul]
  have hnd : (primes1000.filter (· > n)).Nodup := primes1000_nodup.filter _
  rw [← List.prod_toFinset _ hnd]
  have hset : (primes1000.filter (· > n)).toFinset = (Finset.Ico (n + 1) 1001).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_primes1000_iff,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hp⟩, h2⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [hset]
  apply Finset.prod_congr rfl; intro p _; ring

private lemma listProdDen_eq (n : ℕ) (_hn : n ≤ 1000) :
    listProdDen n = ∏ p ∈ (Finset.Ico (n + 1) 1001).filter Nat.Prime, ((p - n) * (8 * p - n)) := by
  unfold listProdDen
  rw [foldl_mul_eq_prod, one_mul]
  have hnd : (primes1000.filter (· > n)).Nodup := primes1000_nodup.filter _
  rw [← List.prod_toFinset _ hnd]
  have hset : (primes1000.filter (· > n)).toFinset = (Finset.Ico (n + 1) 1001).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_primes1000_iff,
      Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hp⟩, h2⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [hset]

private lemma w27_eq : w27 = primorial 27 := by
  unfold w27 primorial
  rw [foldl_mul_eq_prod, one_mul]
  have hnd : (primes1000.filter (· ≤ 27)).Nodup := primes1000_nodup.filter _
  change ((primes1000.filter (· ≤ 27)).map id).prod = _
  rw [← List.prod_toFinset _ hnd]
  have hset : (primes1000.filter (· ≤ 27)).toFinset = (Finset.range 28).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_primes1000_iff,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, h2⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [hset]
  rfl

private lemma primorial_totient_eq (n : ℕ) :
    (primorial n).totient = ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    unfold primorial
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hcop : Nat.Coprime (k + 1) (primorial k) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have := (hp.dvd_primorial_iff).mp hdvd
        omega
      unfold primorial at hcop ih
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih]
    · exact ih

private lemma phiW27_eq : phiW27 = (primorial 27).totient := by
  rw [primorial_totient_eq]
  unfold phiW27
  rw [foldl_mul_eq_prod, one_mul]
  have hnd : (primes1000.filter (· ≤ 27)).Nodup := primes1000_nodup.filter _
  rw [← List.prod_toFinset _ hnd]
  have hset : (primes1000.filter (· ≤ 27)).toFinset = (Finset.range 28).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_primes1000_iff,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, h2⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [hset]

private lemma checkAllSmallLoop_sound (n fac w phiW : ℕ) (ds : List ℕ)
    (hn1 : 1 ≤ n) (hn_end : n + ds.length ≤ 1000)
    (hfac : fac = (n - 1).factorial)
    (hw : w = primorial (n - 1))
    (hphi : phiW = (primorial (n - 1)).totient)
    (hok : checkAllSmallLoop n fac w phiW ds = true) :
    ∀ k, n ≤ k → k < n + ds.length →
      ∃ d : ℕ, checkOneSmall k k.factorial (primorial k) (primorial k).totient d = true := by
  induction ds generalizing n fac w phiW with
  | nil =>
    intro k hnk hlt; simp at hlt; omega
  | cons d ds ih =>
    unfold checkAllSmallLoop at hok
    simp only [List.length_cons] at hn_end
    set fac' := fac * n
    set isP := isPrimeFast n
    set w' := if isP = true then w * n else w
    set phiW' := if isP = true then phiW * (n - 1) else phiW
    have hsplit : checkOneSmall n fac' w' phiW' d = true ∧
        checkAllSmallLoop (n + 1) fac' w' phiW' ds = true := by
      dsimp only at hok
      by_cases h : checkOneSmall n fac' w' phiW' d = true
      · rw [if_pos h] at hok; exact ⟨h, hok⟩
      · rw [if_neg h] at hok; simp at hok
    have hfac' : fac' = n.factorial := by
      dsimp only [fac']
      rw [hfac, show n = (n - 1) + 1 by omega, Nat.factorial_succ, mul_comm]
      simp
    have hw' : w' = primorial n := by
      dsimp only [w', isP]
      have hstep : primorial n = if n.Prime then primorial (n - 1) * n else primorial (n - 1) := by
        unfold primorial
        rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
        rw [show n - 1 + 1 = n by omega]
        split_ifs with hp
        · rw [Finset.prod_insert (by simp), mul_comm]
        · rfl
      rw [hstep, hw]
      have hiff := isPrimeFast_iff_prime (by omega : n ≤ 1000)
      by_cases hp : n.Prime
      · rw [if_pos hp, if_pos (hiff.mpr hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mp h))]
    have hphi' : phiW' = (primorial n).totient := by
      dsimp only [phiW', isP]
      rw [primorial_totient_eq, hphi, primorial_totient_eq]
      have hstep : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p - 1)) =
          if n.Prime then (∏ p ∈ (Finset.range (n - 1 + 1)).filter Nat.Prime, (p - 1)) * (n - 1)
          else ∏ p ∈ (Finset.range (n - 1 + 1)).filter Nat.Prime, (p - 1) := by
        rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
        rw [show n - 1 + 1 = n by omega]
        split_ifs with hp
        · rw [Finset.prod_insert (by simp), mul_comm]
        · rfl
      rw [hstep]
      have hiff := isPrimeFast_iff_prime (by omega : n ≤ 1000)
      by_cases hp : n.Prime
      · rw [if_pos hp, if_pos (hiff.mpr hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mp h))]
    intro k hnk hklt
    simp only [List.length_cons] at hklt
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · exact ⟨d, by rw [← hphi', ← hfac', ← hw']; exact hsplit.1⟩
    · exact ih (n + 1) fac' w' phiW'
        (by omega) (by omega) (by simp [hfac']) (by simp [hw']) (by simp [hphi']) hsplit.2
        k hlt (by omega)

private lemma H1_small (n : ℕ) (hn28 : 28 ≤ n) (hn199 : n ≤ 199) :
    let N := n.factorial
    let W := ∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q
    let Y := Nat.nthRoot 3 N
    let P := (Finset.Ico (n + 1) (Y + 1)).filter Nat.Prime
    let K := n ^ 2 * (3 ^ n + Y)
    K * (∏ p ∈ P, 8 * p ^ 2) ≤
      (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W) *
        ∏ p ∈ P, (p - n) * (8 * p - n) := by
  dsimp only
  set N := n.factorial
  set W := primorial n
  set Y := Nat.nthRoot 3 N
  set P := (Finset.Ico (n + 1) (Y + 1)).filter Nat.Prime
  set K := n ^ 2 * (3 ^ n + Y)
  have hW_eq : (∏ q ∈ (Finset.range (n + 1)).filter Nat.Prime, q) = W := rfl
  rw [hW_eq]
  have hlen : smallDList.length = 172 := by decide +kernel
  obtain ⟨d, hd⟩ := checkAllSmallLoop_sound 28 fac27 w27 phiW27 smallDList
    (by norm_num) (by rw [hlen]; norm_num) rfl w27_eq phiW27_eq checkAllSmall_ok
    n hn28 (by rw [hlen]; omega)
  unfold checkOneSmall at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨⟨⟨⟨⟨h1000y, hy3_le⟩, hN_lt_y1⟩, hN_le_2c⟩, hcd_pow⟩, hE_nat⟩, hmain_small⟩
  set y := icbrtFast N
  set c := Nat.log2 N + 1
  set e := computeE n d
  have hY_eq : Y = y := by
    apply Nat.nthRoot_eq_of_le_of_lt
    · have : y ^ 3 = y * y * y := by ring
      rw [this]; exact hy3_le
    · have : (y + 1) ^ 3 = (y + 1) * (y + 1) * (y + 1) := by ring
      rw [this]; exact hN_lt_y1
  have h1000Y : 1000 ≤ Y := hY_eq ▸ h1000y
  -- Step 1: Bound tail product over (1000, Y] by 2^e
  set P1 := (Finset.Ico (n + 1) 1001).filter Nat.Prime
  set P2 := (Finset.Ico 1001 (Y + 1)).filter Nat.Prime
  have htail_2e : ∏ p ∈ P2, (8 * p ^ 2) ≤ 2 ^ e * ∏ p ∈ P2, ((p - n) * (8 * p - n)) := by
    have htail_log := log_tail_prod_le (n := n) (M := 1000) (Y := Y)
      (by omega) (by norm_num) (by omega) h1000Y (828 / 1000) (by norm_num)
      (fun k hk _ => S_sub_S1000_le hk)
    -- Bound log(log Y / log 1000) <= (d / 50) * log 2
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    obtain ⟨h1000l, h1000u⟩ := log_1000_bounds
    obtain ⟨h2l, h2u⟩ := log_two_bounds
    have hlogY_ub : Real.log (Y : ℝ) ≤ (c : ℝ) / 3 * (6932 / 10000) := by
      have hy3' : y ^ 3 ≤ N := by
        have : y ^ 3 = y * y * y := by ring
        rw [this]; exact hy3_le
      have hY3 : Y ^ 3 ≤ 2 ^ c := (hY_eq ▸ hy3').trans hN_le_2c
      have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < Y) 3))
        (Nat.cast_le.mpr hY3)
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at h
      norm_num at h
      have hc0 : (0 : ℝ) ≤ c := by positivity
      nlinarith only [h, h2u, hc0]
    have hlog_ratio_le : Real.log (Real.log (Y : ℝ) / Real.log (1000 : ℝ)) ≤
        ((d : ℝ) / 50) * Real.log 2 := by
      have hle_div : Real.log (Y : ℝ) / Real.log (1000 : ℝ) ≤
          ((c : ℝ) * 6932) / (3 * 69059) := by
        rw [div_le_div_iff₀ (by linarith only [h1000l]) (by norm_num)]
        nlinarith only [hlogY_ub, h1000l, hlogY_pos]
      have hc_pos_nat : 0 < c := by dsimp [c]; omega
      have hpow_log : Real.log ((((c * 6932) ^ 50 : ℕ) : ℝ)) ≤
          Real.log ((((3 * 69059) ^ 50 * 2 ^ d : ℕ) : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (pow_pos (mul_pos hc_pos_nat (by norm_num)) 50))
          (Nat.cast_le.mpr hcd_pow)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow] at hpow_log
      norm_num at hpow_log
      have hc_pos : (0 : ℝ) < c := by positivity
      have h1 : Real.log (((c : ℝ) * 6932) / (3 * 69059)) ≤ ((d : ℝ) / 50) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num)]
        linarith only [hpow_log]
      exact (Real.log_le_log (div_pos hlogY_pos (by linarith only [h1000l])) hle_div).trans h1
    clear hcd_pow
    -- Bound tail_log <= e * log 2 using hE_nat
    have htail_le_e :
        (9 / 8 : ℝ) * (n : ℝ) *
          (Real.log (Real.log (Y : ℝ) / Real.log (1000 : ℝ)) +
            (828 / 1000 + 1 / (1000 : ℝ)) / Real.log (1000 : ℝ)) +
          (1 / (2 * (1 - (n : ℝ) / (1000 : ℝ))) +
            1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) *
            (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) ≤ (e : ℝ) * Real.log 2 := by
      have hn_r : (28 : ℝ) ≤ n := by exact_mod_cast hn28
      have hn199_r : (n : ℝ) ≤ 199 := by exact_mod_cast hn199
      have h1000n : (0 : ℝ) < 1000 - (n : ℝ) := by linarith only [hn199_r]
      have hc1 : (828 / 1000 + 1 / (1000 : ℝ)) / Real.log (1000 : ℝ) ≤
          (1733 / 10000 : ℝ) * Real.log 2 := by
        rw [div_le_iff₀ (by linarith only [h1000l] : 0 < Real.log (1000 : ℝ))]
        nlinarith only [h1000l, h2l]
      have hquad :
          (1 / (2 * (1 - (n : ℝ) / (1000 : ℝ))) +
            1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) *
            (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) ≤
          (2461 / 10000 : ℝ) * (n : ℝ) ^ 2 / (1000 - (n : ℝ)) * Real.log 2 := by
        have h1 : 1 / (2 * (1 - (n : ℝ) / (1000 : ℝ))) = 500 / (1000 - (n : ℝ)) := by
          field_simp [h1000n.ne']; ring
        have h2 : 1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ)))) ≤ 1 / 120 := by
          rw [one_div_le_one_div (by linarith) (by norm_num)]
          linarith
        have h3 : 500 / (1000 - (n : ℝ)) + 1 / 120 ≤ 61000 / (120 * (1000 - (n : ℝ))) := by
          have : 500 / (1000 - (n : ℝ)) + 1 / 120 =
              (60000 + (1000 - (n : ℝ))) / (120 * (1000 - (n : ℝ))) := by
            field_simp [h1000n.ne']; ring
          rw [this]
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h4 : 61000 / (120 * (1000 - (n : ℝ))) * (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) ≤
            (2461 / 10000 : ℝ) * (n : ℝ) ^ 2 / (1000 - (n : ℝ)) * Real.log 2 := by
          have heq1 : 61000 / (120 * (1000 - (n : ℝ))) * (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) =
              (61000 / (120 * 2982) : ℝ) * ((n : ℝ) ^ 2 / (1000 - (n : ℝ))) := by
            field_simp [h1000n.ne']; ring
          have heq2 : (2461 / 10000 : ℝ) * (n : ℝ) ^ 2 / (1000 - (n : ℝ)) * Real.log 2 =
              ((2461 / 10000 : ℝ) * Real.log 2) * ((n : ℝ) ^ 2 / (1000 - (n : ℝ))) := by ring
          rw [heq1, heq2]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [h2l]
        have hnn : 0 ≤ (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) := by positivity
        rw [h1]
        have hcomb : (500 / (1000 - (n : ℝ)) + 1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) *
            (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) ≤
            61000 / (120 * (1000 - (n : ℝ))) * (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) := by
          have : (500 / (1000 - (n : ℝ)) + 1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) ≤
              61000 / (120 * (1000 - (n : ℝ))) := by linarith
          calc (500 / (1000 - (n : ℝ)) + 1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) *
                (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6))
              = (500 / (1000 - (n : ℝ)) + 1 / (128 * (1 - (n : ℝ) / (8 * (1000 : ℝ))))) *
                ((n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6))) := by ring
            _ ≤ 61000 / (120 * (1000 - (n : ℝ))) * ((n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6))) :=
                mul_le_mul_of_nonneg_right this hnn
            _ = 61000 / (120 * (1000 - (n : ℝ))) * (n : ℝ) ^ 2 / (3 * ((1000 : ℝ) - 6)) := by ring
        exact hcomb.trans h4
      have hE_r :
          9 * (n : ℝ) * (200 * (d : ℝ) + 1733) * (1000 - (n : ℝ)) + 8 * 2461 * (n : ℝ) ^ 2 ≤
          80000 * (1000 - (n : ℝ)) * (e : ℝ) := by
        have hsub : ((1000 - n : ℕ) : ℝ) = 1000 - (n : ℝ) := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : n ≤ 1000)
        have hcast : ((9 * n * (200 * d + 1733) * (1000 - n) + 8 * 2461 * n * n : ℕ) : ℝ) ≤
            ((80000 * (1000 - n) * e : ℕ) : ℝ) := Nat.cast_le.mpr hE_nat
        push_cast at hcast
        rw [hsub] at hcast
        have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
        linarith [hcast, hsq]
      have hdiv_E : (9 / 8 : ℝ) * (n : ℝ) * ((d : ℝ) / 50 + 1733 / 10000) +
          (2461 / 10000 : ℝ) * (n : ℝ) ^ 2 / (1000 - (n : ℝ)) ≤ (e : ℝ) := by
        have hden : 0 < 80000 * (1000 - (n : ℝ)) := by positivity
        rw [← mul_le_mul_iff_right₀ hden]
        have hsimp : 80000 * (1000 - (n : ℝ)) *
            ((9 / 8 : ℝ) * (n : ℝ) * ((d : ℝ) / 50 + 1733 / 10000) +
              (2461 / 10000 : ℝ) * (n : ℝ) ^ 2 / (1000 - (n : ℝ))) =
            9 * (n : ℝ) * (200 * (d : ℝ) + 1733) * (1000 - (n : ℝ)) + 8 * 2461 * (n : ℝ) ^ 2 := by
          field_simp [h1000n.ne']
          ring
        rw [hsimp]
        exact hE_r
      have hlog2_pos : 0 < Real.log 2 := by linarith
      have hmul_log2 := mul_le_mul_of_nonneg_right hdiv_E hlog2_pos.le
      have hlin1 : (9 / 8 : ℝ) * (n : ℝ) *
          (Real.log (Real.log (Y : ℝ) / Real.log (1000 : ℝ)) +
            (828 / 1000 + 1 / (1000 : ℝ)) / Real.log (1000 : ℝ)) ≤
          (9 / 8 : ℝ) * (n : ℝ) * ((d : ℝ) / 50 + 1733 / 10000) * Real.log 2 := by
        have hsum_le : Real.log (Real.log (Y : ℝ) / Real.log (1000 : ℝ)) +
            (828 / 1000 + 1 / (1000 : ℝ)) / Real.log (1000 : ℝ) ≤
            ((d : ℝ) / 50 + 1733 / 10000) * Real.log 2 := by
          linarith [hlog_ratio_le, hc1]
        have h := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (9 / 8 : ℝ) * (n : ℝ))
        linarith
      linarith [hlin1, hquad, hmul_log2]
    have hP2_num_pos : 0 < ∏ p ∈ P2, (8 * p ^ 2) :=
      Finset.prod_pos (fun p hp => by
        simp only [P2, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by norm_num) (pow_pos (by omega) 2))
    have hP2_den_pos : 0 < ∏ p ∈ P2, ((p - n) * (8 * p - n)) :=
      Finset.prod_pos (fun p hp => by
        simp only [P2, Finset.mem_filter, Finset.mem_Ico] at hp
        exact mul_pos (by omega) (by omega))
    have hlog_ineq :
        Real.log ((∏ p ∈ P2, (8 * p ^ 2) : ℕ) : ℝ) ≤
          Real.log ((2 ^ e * ∏ p ∈ P2, ((p - n) * (8 * p - n)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.log_mul (by positivity) (Nat.cast_pos.mpr hP2_den_pos).ne', Real.log_pow]
      have h1000_cast : ((1000 : ℕ) : ℝ) = (1000 : ℝ) := by norm_num
      have h1001_eq : (1000 + 1 : ℕ) = 1001 := rfl
      rw [h1001_eq, h1000_cast] at htail_log
      linarith [htail_log, htail_le_e]
    have hr_ineq : ((∏ p ∈ P2, (8 * p ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ e * ∏ p ∈ P2, ((p - n) * (8 * p - n)) : ℕ) : ℝ) := by
      by_contra hlt; push Not at hlt
      have := Real.log_lt_log (Nat.cast_pos.mpr (mul_pos (pow_pos (by norm_num) e) hP2_den_pos)) hlt
      linarith
    exact_mod_cast hr_ineq
  clear hcd_pow
  -- Step 2: Combine P = P1 ∪ P2 with hmain_small
  have hP_union : P = P1 ∪ P2 := by
    ext p
    simp only [P, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h1001 : p < 1001
      · exact Or.inl ⟨⟨h1, h1001⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    omega
  rw [listProdNum_eq n (by omega), listProdDen_eq n (by omega)] at hmain_small
  have hK_eq : n * n * (3 ^ n + y) = K := by
    rw [← hY_eq]; dsimp [K]; ring
  rw [hK_eq] at hmain_small
  set Pref := (N / 2 / W - ((N / 4 + 2) / W + 1)) * W.totient * (N / (2 * n) / W)
  have hP_num : ∏ p ∈ P, (8 * p ^ 2) = (∏ p ∈ P1, (8 * p ^ 2)) * ∏ p ∈ P2, (8 * p ^ 2) := by
    rw [hP_union, Finset.prod_union hP12_disj]
  have hP_den : ∏ p ∈ P, ((p - n) * (8 * p - n)) =
      (∏ p ∈ P1, ((p - n) * (8 * p - n))) * ∏ p ∈ P2, ((p - n) * (8 * p - n)) := by
    rw [hP_union, Finset.prod_union hP12_disj]
  rw [hP_num, hP_den]
  calc K * ((∏ p ∈ P1, (8 * p ^ 2)) * ∏ p ∈ P2, (8 * p ^ 2))
      = (K * ∏ p ∈ P1, (8 * p ^ 2)) * ∏ p ∈ P2, (8 * p ^ 2) := by ring
    _ ≤ (K * ∏ p ∈ P1, (8 * p ^ 2)) * (2 ^ e * ∏ p ∈ P2, ((p - n) * (8 * p - n))) :=
        Nat.mul_le_mul_left _ htail_2e
    _ = (K * (∏ p ∈ P1, (8 * p ^ 2)) * 2 ^ e) * ∏ p ∈ P2, ((p - n) * (8 * p - n)) := by ring
    _ ≤ (Pref * ∏ p ∈ P1, ((p - n) * (8 * p - n))) * ∏ p ∈ P2, ((p - n) * (8 * p - n)) :=
        Nat.mul_le_mul_right _ hmain_small
    _ = Pref * ((∏ p ∈ P1, ((p - n) * (8 * p - n))) * ∏ p ∈ P2, ((p - n) * (8 * p - n))) := by ring

end OMA.OeisA005115R2H1

theorem OMA.solution : OMA.R_oeis_a005115_R2.H1 := by
  intro n hn
  by_cases h200 : 200 ≤ n
  · exact OMA.OeisA005115R2H1.H1_large n h200
  · exact OMA.OeisA005115R2H1.H1_small n hn (by omega)
