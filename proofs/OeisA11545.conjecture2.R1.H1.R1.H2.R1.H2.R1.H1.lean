import OMAReductions.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
/-! Machin's identity with integer rounding at 1630 decimal places.
The scale leaves at least eight spare places above every tested exponent. -/
namespace DecimalGap

def den (q i : ℕ) := q ^ (2*i+1) * (2*i+1)

def approx (D q : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => approx D q i + (-1)^i * (↑(D / den q i) : ℤ)

def scale : ℕ := 10^1630

def lower : ℤ := 16 * approx scale 5 1200 - 4 * approx scale 239 360 - 30000

def check (a : ℤ) : ℕ → Bool
  | 0 => true
  | i+1 => check a i &&
      decide (a % (10^(1630-(812+i))) + 3000000 < 10^(1630-(812+i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma verified : check lower 811 = true := by decide +kernel
open Real Finset Filter Topology

lemma machin : π = 16 * arctan (1/5) - 4 * arctan (1/239) := by
  have a : 2 * arctan (1/5) = arctan (5/12) := by
    rw [two_mul_arctan (by norm_num) (by norm_num)]; norm_num
  have b : 2 * arctan (5/12) = arctan (120/119) := by
    rw [two_mul_arctan (by norm_num) (by norm_num)]; norm_num
  have c : arctan 1 + arctan (1/239) = arctan (120/119) := by
    rw [arctan_add (by norm_num)]; norm_num
  rw [arctan_one] at c
  linarith

lemma rounded (D q n : ℕ) (hq : 1 < q) :
    |(∑ i ∈ range n, (-1 : ℝ)^i * ((D : ℝ) / den q i)) - approx D q n| ≤ n := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    have hd : 0 < den q n := by unfold den; positivity
    have e : |(D : ℝ) / den q n - ↑(D / den q n)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le), sub_le_iff_le_add',
        div_le_iff₀ (by positivity)]
      rw [add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := D) hd).le
    rw [sum_range_succ, approx, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, add_sub_add_comm, ← mul_sub,
      Nat.cast_succ]
    apply (abs_add_le _ _).trans
    simpa [abs_mul] using add_le_add ih e

lemma bound (D q k : ℕ) (hq : 1 < q) (hD : D ≤ den q (2*k)) :
    |(D : ℝ) * arctan (1/q) - approx D q (2*k)| ≤ ↑(2*k : ℕ) + (1 : ℝ) := by
  let f (i : ℕ) : ℝ := (D : ℝ) / den q i
  have pos (i : ℕ) : 0 < den q i := by unfold den; positivity
  have anti : Antitone f := by
    intro i j hij
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast pos i)
    norm_cast
    unfold den
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hs : HasSum (fun i => (-1 : ℝ)^i * f i) (D * arctan (1/q)) := by
    have hx : ‖(1 : ℝ) / q‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]; simpa
    convert (Real.hasSum_arctan hx).mul_left (D : ℝ) using 1 <;> try rfl
    funext i
    dsimp [f, den]
    rw [div_pow, one_pow, Nat.cast_mul, Nat.cast_pow]
    ring
  have lo := anti.alternating_series_le_tendsto hs.tendsto_sum_nat k
  have hi := anti.tendsto_le_alternating_series hs.tendsto_sum_nat k
  rw [sum_range_succ, show (-1 : ℝ)^(2*k) = 1 by simp, one_mul] at hi
  have small : f (2*k) ≤ 1 := (div_le_one (by exact_mod_cast pos (2*k))).mpr (by exact_mod_cast hD)
  have e := abs_le.mp (rounded D q (2*k) hq)
  dsimp [f] at lo hi small
  rw [abs_le]
  constructor <;> linarith

lemma interval : (lower : ℝ) ≤ scale * π ∧ (scale : ℝ) * π ≤ lower + 60000 := by
  have a := abs_le.mp (bound scale 5 600 (by decide) (by decide +kernel))
  have b := abs_le.mp (bound scale 239 180 (by decide) (by decide +kernel))
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, show 2 * 600 = (1200 : ℕ) by decide,
    show 2 * 180 = (360 : ℕ) by decide] at a b
  rw [machin]
  unfold lower
  push_cast
  constructor <;> linarith

lemma gaps (a : ℤ) (k : ℕ) (h : check a k = true) (i : ℕ) (hi : i < k) :
    a % (10^(1630-(812+i))) + 3000000 < 10^(1630-(812+i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.2
    exact ih h.1 lt

-- A hit would put a multiple of m in the interval (π m², π m² + 2].
lemma exclude (m q a : ℤ) (hm : 0 < m) (hq : 0 < q)
    (size : q ≤ 1000000 * m) (gap : a % q + 3000000 < q)
    (lo : (a : ℝ) ≤ (m : ℝ) * q * π) (hi : (m : ℝ) * q * π ≤ a + 60000) :
    ⌊π * (m : ℝ)^2⌋ % m ≠ m - 2 := by
  intro hit
  let y := π * (m : ℝ)^2
  let k := ⌊y⌋ / m
  have eq : ⌊y⌋ = m - 2 + m * k := by
    rw [← hit]
    exact (Int.emod_add_mul_ediv _ _).symm
  have dq := Int.emod_add_mul_ediv a q
  have lowerBound : q * (a / q) ≤ a := by
    linarith [Int.emod_nonneg a hq.ne']
  have upperBound : a + 3000000 < q * (a / q + 1) := by linarith
  have low : (a / q : ℤ) * m ≤ ⌊y⌋ := by
    apply Int.le_floor.mpr
    have e : (q : ℝ) * ↑(a / q) ≤ a := by exact_mod_cast lowerBound
    rw [Int.cast_mul]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by exact_mod_cast hq)
    dsimp [y]
    linarith only [mul_le_mul_of_nonneg_right (e.trans lo)
      (show (0 : ℝ) ≤ m by positivity)]
  have kl : a / q ≤ k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show k + 1 ≤ a / q by omega) hm.le
    linarith
  have a1 : a + 3000000 < q * (k + 1) :=
    upperBound.trans_le (mul_le_mul_of_nonneg_left (by omega) hq.le)
  have last : (a + 60000) * m < q * ⌊y⌋ := by
    rw [eq]
    linarith only [mul_lt_mul_of_pos_right a1 hm, size, hm]
  have z : ((a : ℝ) + 60000) * m < (q : ℝ) * ↑⌊y⌋ := by exact_mod_cast last
  have h := mul_le_mul_of_nonneg_left (Int.floor_le y) (show (0 : ℝ) ≤ q by positivity)
  dsimp [y] at h z
  linarith only [z, h, mul_le_mul_of_nonneg_right hi (show (0 : ℝ) ≤ m by positivity)]

end DecimalGap

open DecimalGap

theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu m y hit
  let q : ℤ := 10^(1630-n)
  have gap := gaps lower 811 verified (n-812) (by omega)
  rw [show 812 + (n-812) = n by omega] at gap
  have sz : q ≤ 1000000 * m := by
    change (10 : ℤ)^(1630-n) ≤ 10^6 * 10^n
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have eq : (scale : ℝ) = (m : ℝ) * q := by
    unfold scale m q
    simp only [Nat.cast_pow, Int.cast_pow, Nat.cast_ofNat, Int.cast_ofNat]
    rw [← pow_add, Nat.add_sub_of_le (by omega : n ≤ 1630)]
  have bounds := interval
  rw [eq] at bounds
  exact (exclude m q lower (by unfold m; positivity) (by unfold q; positivity)
    sz gap bounds.1 bounds.2 hit).elim
