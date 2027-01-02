import OMAStatements.S_oeis_a172468
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a172468

open Real Set

lemma logTwo_pos : 0 < log 2 := log_pos (by norm_num)

lemma height_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t < π / 2) :
    0 < height n t := by
  unfold height
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpi : 0 < 2 * π * (n : ℝ) := by positivity
  linarith

lemma cos_pos' {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 2) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₁⟩

lemma log_quotient_bound {x a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    log (x / a) ≤ log (b / a) + (x / b - 1) := by
  have he : x / a = b / a * (x / b) := by field_simp
  rw [he, log_mul (div_ne_zero hb.ne' ha.ne') (div_ne_zero hx.ne' hb.ne')]
  gcongr
  exact log_le_sub_one_of_pos (div_pos hx hb)

lemma log_cos_bound {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 2) :
    -log (cos t) ≤ tan t := by
  have hc := cos_pos' h₀ h₁
  have ht := (le_tan h₀ h₁).trans' h₀
  have hsq := one_add_tan_sq_mul_cos_sq_eq_one hc.ne'
  have hsec : (cos t)⁻¹ ≤ 1 + tan t := by
    have hsecSq : ((cos t)⁻¹) ^ 2 = 1 + tan t ^ 2 := by
      rw [inv_pow, inv_eq_one_div, div_eq_iff (pow_ne_zero _ hc.ne')]
      exact hsq.symm
    nlinarith [sq_nonneg ((cos t)⁻¹ - (1 + tan t))]
  rw [← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr hc)).trans (by linarith)

lemma equation_lower {n : ℕ} (hn : 0 < n) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t < π / 2) :
    (height n t - 1) * tan t - log (height n t / (log 2 / 2)) ≤ branchEquation n t := by
  unfold branchEquation
  rw [log_div (height_pos hn h₁).ne' (by positivity : log 2 / 2 ≠ 0)]
  linarith [log_cos_bound h₀ h₁]

lemma log_base_bound {b : ℝ} {k : ℕ}
    (hb : 0 < b) (hk : b / (log 2 / 2) < (2.718 : ℝ) ^ k) :
    log (b / (log 2 / 2)) < k := by
  have h₁ : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.718 : ℝ)) h₁ k
  rw [← exp_nat_mul, mul_one] at h₂
  exact (log_lt_iff_lt_exp (by positivity)).2 (hk.trans_le h₂)

-- The tangent bound reduces the angular estimate to logarithms at four fixed heights.
lemma equation_pos {n : ℕ} (hn : 0 < n) {t b : ℝ} {k : ℕ}
    (ht : 0 < t) (htπ : t < π / 2) (hb : 1 < b) (hy : b ≤ height n t)
    (hk : b / (log 2 / 2) < (2.718 : ℝ) ^ k)
    (hbt : 1 / b ≤ t) (hkt : (k : ℝ) < (b - 1) * t) : 0 < branchEquation n t := by
  have hb₀ : 0 < b := by linarith
  have hlog := log_quotient_bound (a := log 2 / 2) (by positivity) hb₀ (height_pos hn htπ)
  have hmul : (height n t - b) / b ≤ (height n t - b) * t := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hbt (sub_nonneg.mpr hy)
  rw [sub_div, div_self hb₀.ne'] at hmul
  have hlogb := log_base_bound hb₀ hk
  have hlogY : log (height n t / (log 2 / 2)) < (height n t - 1) * t := by
    linarith
  have htan := mul_le_mul_of_nonneg_left (le_tan ht.le htπ)
    (show 0 ≤ height n t - 1 by linarith)
  linarith [equation_lower hn ht.le htπ]

lemma height_lower {n j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t < π / 2) :
    (6 : ℝ) * j ≤ height n t := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hpi := mul_le_mul_of_nonneg_right (by linarith [pi_gt_three] : 6 ≤ 2 * π)
    (Nat.cast_nonneg n)
  unfold height
  linarith

lemma equation_pos_at {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : 0 < t)
    (htπ : t < π / 2) (j k : ℕ) (hj : j ≤ n) (hj₀ : 1 < (6 : ℝ) * j)
    (hkt : (k : ℝ) < (6 * j - 1) * t) (hjt : 1 / ((6 : ℝ) * j) ≤ t)
    (hexp : ((6 : ℝ) * j) / (0.693 : ℝ) * 2 < (2.718 : ℝ) ^ k) :
    0 < branchEquation n t := by
  refine equation_pos hn ht htπ hj₀ (height_lower hj htπ) ?_ hjt hkt
  have : (0.693 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  calc
    _ ≤ ((6 : ℝ) * j) / 0.693 * 2 := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) this.le
    _ < _ := hexp

-- Positivity holds throughout each excluded interval. No uniqueness
-- of the zero is required.
lemma root_exists {n : ℕ} (hn : 0 < n) :
    ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ branchEquation n t = 0 := by
  let b : ℝ := 61 / 100
  have hb : 0 < b := by norm_num [b]
  have hbπ : b < π / 2 := by linarith [pi_gt_three]
  have hC : ContinuousOn (branchEquation n) (Icc 0 b) := by
    intro t ht
    have h := ht.2.trans_lt hbπ
    have c := (cos_pos' ht.1 h).ne'
    have y : ContinuousAt (height n) t := continuousAt_const.sub continuousAt_id
    exact (((y.mul (continuousAt_tan.mpr c)).add (Real.continuous_cos.continuousAt.log c)).sub
      (y.log (height_pos hn h).ne')).add_const _ |>.continuousWithinAt
  have hb' : 0 < branchEquation n b :=
    equation_pos_at hn hb hbπ 1 3 hn (by norm_num) (by norm_num [b]) (by norm_num [b]) (by norm_num)
  have h₀ : branchEquation n 0 < 0 := by
    have hY : log 2 / 2 < height n 0 := by
      have := height_lower (n := n) (j := 1) hn (show (0 : ℝ) < π / 2 by positivity)
      norm_num at this
      linarith [log_two_lt_d9]
    simpa [branchEquation] using sub_neg.mpr (log_lt_log (by positivity : 0 < log 2 / 2) hY)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb.le hC
    (show 0 ∈ Icc (branchEquation n 0) (branchEquation n b) from
      ⟨h₀.le, hb'.le⟩)
  exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; linarith), ht.2.trans_lt hbπ, he⟩

noncomputable section

def rate : ℝ := (log 2)⁻¹

lemma rate_lower : 1.442695040 < rate := by
  rw [rate, inv_eq_one_div, lt_div_iff₀ logTwo_pos]
  linarith [log_two_lt_d9]

lemma rate_upper : rate < 1.442695042 := by
  rw [rate, inv_eq_one_div, div_lt_iff₀ logTwo_pos]
  linarith [log_two_gt_d9]

def position (n : ℕ) : ℝ := Int.fract (((n : ℝ) + 2) * rate)

def width (t : ℝ) : ℝ := (7 / 4 + t / (2 * π)) * rate - 5 / 2

lemma width_lower {t : ℝ} (ht : 0 ≤ t) : 0.024 < width t := by
  have h : 0 ≤ t / (2 * π) * rate := by
    exact mul_nonneg (by positivity) (by linarith [rate_lower])
  unfold width
  rw [add_mul]
  linarith [rate_lower]

lemma width_upper {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    width t ≤ (7 / 4 + b / 6) * 1.442695042 - 5 / 2 := by
  have h : t / (2 * π) ≤ b / 6 := calc
    _ ≤ t / 6 := div_le_div_of_nonneg_left ht (by norm_num) (by linarith [pi_gt_three])
    _ ≤ _ := by linarith
  have h₀ : 0 ≤ b := ht.trans htb
  unfold width
  exact sub_le_sub_right
    (mul_le_mul (by linarith) rate_upper.le (by linarith [rate_lower]) (by positivity)) _

lemma floor_test {x c : ℝ} (_hc₀ : 0 < c) (hc₁ : c < 1) :
    ⌊x⌋ - 2 - ⌊x - c - 2⌋ = 1 ↔ Int.fract x < c := by
  have hx : x - c - 2 = x - c + ((-2 : ℤ) : ℝ) := by push_cast; ring
  rw [hx, Int.floor_add_intCast]
  have he : (⌊x⌋ - 2 - (⌊x - c⌋ + -2) = 1) ↔ ⌊x - c⌋ = ⌊x⌋ - 1 := by omega
  rw [he, Int.floor_eq_iff]
  push_cast
  have hfloor := Int.floor_le x
  unfold Int.fract
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor <;> linarith

lemma member_iff {n : ℕ} :
    member n ↔ 0 < n ∧ ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ branchEquation n t = 0 ∧
      position n < width t := by
  unfold member
  refine and_congr_right fun hn => exists_congr fun t => and_congr_right fun ht₀ =>
    and_congr_right fun htπ => and_congr_right fun _ => ?_
  have hw₀ : 0 < width t := by linarith [width_lower ht₀.le]
  have hw₁ : width t < 1 := by
    linarith [width_upper ht₀.le (show t ≤ 2 by linarith [pi_lt_four])]
  have hy : height n t / (2 * π * log 2) + 1 / 2 =
      ((n : ℝ) + 2) * rate - width t - 2 := by
    unfold height width rate
    field_simp [pi_ne_zero,logTwo_pos.ne']
    ring
  rw [hy,div_eq_mul_inv]
  exact floor_test hw₀ hw₁

lemma member_of_small {n : ℕ} (hn : 0 < n) (h : position n < 0.024) :
    member n := by
  obtain ⟨t, ht₀, htπ, ht⟩ := root_exists hn
  exact member_iff.mpr ⟨hn, t, ht₀, htπ, ht, h.trans (width_lower ht₀.le)⟩

-- A short list of possible shifts is determined by linear inequalities
-- in an integer offset. These bounds enclose a million times the rate.
lemma scale {i : ℕ} (hi : 0 < i) (z a b : ℤ)
    (lo : (a:ℝ) ≤ 1000000*((i:ℝ)*rate-z))
    (up : 1000000*((i:ℝ)*rate-z) < b) :
    1442695*(i:ℤ) < b+1000000*z ∧ a+1000000*z < 1442696*i := by
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  have l := mul_lt_mul_of_pos_left rate_lower h
  have u := mul_lt_mul_of_pos_left rate_upper h
  constructor
  · exact_mod_cast (show (1442695:ℝ)*i < b+1000000*z by linarith)
  · exact_mod_cast (show (a:ℝ)+1000000*z < 1442696*i by linarith)

set_option maxHeartbeats 1200000 in
lemma position_lt {n : ℕ} (h : member n) : position n < 0.031 := by
  obtain ⟨hn,t,h₀,h₁,he,hp⟩ := member_iff.mp h
  let z := ⌊((n:ℝ)+2)*rate⌋
  have hx (b : ℤ) (hb : 1000000 * position n < b) :
      1442695*((n:ℤ)+2) < b+1000000*z ∧ 1000000*z < 1442696*((n:ℤ)+2) := by
    have hpos : 0 ≤ position n := Int.fract_nonneg _
    have u : ((n+2:ℕ):ℝ)*rate-z = position n := by unfold position z Int.fract; push_cast; rfl
    simpa using scale (i:=n+2) (by omega) z 0 b
      (by rw [u];norm_num;linarith) (by rw [u];exact hb)
  have t1 : t < 61/100 := by
    by_contra! e
    exact (equation_pos_at hn h₀ h₁ 1 3 (by omega) (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith) (by norm_num)).ne' he
  have n5 : 5 ≤ n := by
    by_contra! e
    have w := hx 180000 (by push_cast;linarith [width_upper h₀.le t1.le])
    interval_cases n <;> omega
  have t5 : t < 1/5 := by
    by_contra! e
    exact (equation_pos_at hn h₀ h₁ 5 5 (by omega) (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith) (by norm_num)).ne' he
  have n23 : 23 ≤ n := by
    by_contra! e
    have w := hx 75000 (by push_cast;linarith [width_upper h₀.le t5.le])
    interval_cases n <;> omega
  have t23 : t < 9/200 := by
    by_contra! e
    exact (equation_pos_at hn h₀ h₁ 23 6 (by omega) (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith) (by norm_num)).ne' he
  have n50 : 50 ≤ n := by
    by_contra! e
    have w := hx 35700 (by push_cast;linarith [width_upper h₀.le t23.le])
    interval_cases n <;> omega
  have t50 : t < 1/40 := by
    by_contra! e
    exact (equation_pos_at hn h₀ h₁ 50 7 (by omega) (by norm_num)
      (by push_cast;linarith) (by push_cast;linarith) (by norm_num)).ne' he
  linarith [width_upper h₀.le t50.le]

lemma position_add {m k : ℕ} {j : ℤ} {s : ℝ}
    (hs : (k : ℝ) * rate = (j : ℝ) + s)
    (h₀ : 0 ≤ position m + s) (h₁ : position m + s < 1) :
    position (m + k) = position m + s := by
  unfold position at *
  apply Int.fract_eq_iff.mpr
  refine ⟨h₀, h₁, ⟨⌊((m : ℝ) + 2) * rate⌋ + j, ?_⟩⟩
  rw [Nat.cast_add, Int.cast_add, Int.fract]
  linarith

lemma next_exists {m : ℕ} (hm : member m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 61 ∧ member (m + k) := by
  let a : ℝ := 13 - 9 * rate
  let b : ℝ := 52 * rate - 75
  have ha : 0.015 < a := by dsimp [a]; linarith [rate_upper]
  have hab : a < b := by dsimp [a, b]; linarith [rate_lower]
  have hb : b < 0.024 := by dsimp [b]; linarith [rate_upper]
  have hx : 0 ≤ position m := Int.fract_nonneg _
  have hx' := position_lt hm
  by_cases hh : a ≤ position m
  · have he : position (m + 9) = position m - a := by
      simpa [sub_eq_add_neg] using
        (position_add (m := m) (k := 9) (j := 13) (s := -a) (by
          push_cast; dsimp [a]; ring) (by linarith) (by linarith))
    exact ⟨9, by decide, by decide, member_of_small (by omega) (by linarith)⟩
  · have he : position (m + 61) = position m + (b - a) :=
      position_add (k := 61) (j := 88) (by push_cast; dsimp [a, b]; ring)
        (by linarith) (by linarith)
    exact ⟨61, by decide, by decide, member_of_small (by omega) (by linarith)⟩

set_option maxHeartbeats 1200000 in
lemma gap_allowed {m k : ℕ} (hm : member m) (hn : member (m+k))
    (hk : 0 < k) (hK : k ≤ 61) : k = 9 ∨ k = 52 ∨ k = 61 := by
  let z := ⌊(((m+k:ℕ):ℝ)+2)*rate⌋ - ⌊((m:ℝ)+2)*rate⌋
  have e : (k:ℝ)*rate-z = position (m+k)-position m := by
    unfold position z Int.fract
    push_cast
    ring
  have x := position_lt hm
  have y := position_lt hn
  have x₀ : 0 ≤ position m := Int.fract_nonneg _
  have y₀ : 0 ≤ position (m+k) := Int.fract_nonneg _
  have h := scale hk z (-31000) 31000 (by rw [e];push_cast;linarith) (by rw [e];push_cast;linarith)
  interval_cases k <;> omega

end

end OMA.S_oeis_a172468

open OMA.S_oeis_a172468 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172468.main := by
  intro m n hm hn hmn hbetween
  obtain ⟨k, hk, hK, hhit⟩ := next_exists hm
  have hle : n ≤ m + k := by
    by_contra! h
    exact hbetween (m + k) (by omega) h hhit
  have he : m + (n - m) = n := by omega
  exact gap_allowed hm (he.symm ▸ hn) (by omega) (by omega)
