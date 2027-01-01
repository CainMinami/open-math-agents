import OMAStatements.S_mo_301711_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-301711-c2.lean (declaration OMA.S_mo_301711_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof, with A = 1/4 and a(n) = (-1)^⌊√n⌋ (the counterexample of review issue #355834,
-- by chalu72; this Lean proof is independent). On the block n = k² + r (0 ≤ r ≤ 2k) the partial
-- sums S(n) = a(0) + ⋯ + a(n) and T(n) = S(0) + ⋯ + S(n) are S = (-1)^k (r + 1 - k) and
-- 2T = (-1)^k ((r + 1)(r + 2 - 2k) - 2k) (induction on n), so |T(n)| ≤ 8(n + 1). Summation by
-- parts twice gives ∑ a(n) qⁿ = (1 - q)² ∑ T(n) qⁿ, of absolute value at most
-- 8 (1 - q)² ∑ (n + 1) qⁿ = 8 for 0 ≤ q < 1; with q = e^(-y) the series over n ≥ 1 is bounded
-- by 9, hence O(y^(-1/4)) as y → 0⁺. But ∑_{1 ≤ n ≤ m⁴} a(n) = (-1)^(m²) (1 - m²) - 1 has
-- absolute value at least m² - 2, while (m⁴)^(1/4) = m, so the partial sums are not O(x^(1/4)).

namespace W62mo301711

open Finset

/-- The counterexample: `s n = (-1)^⌊√n⌋`. -/
def s (n : ℕ) : ℤ := (-1) ^ Nat.sqrt n

/-- Partial sums `S n = s 0 + ⋯ + s n`. -/
def S (n : ℕ) : ℤ := ∑ m ∈ range (n + 1), s m

/-- Second partial sums `T n = S 0 + ⋯ + S n`. -/
def T (n : ℕ) : ℤ := ∑ m ∈ range (n + 1), S m

theorem s_eq (k r : ℕ) (hr : r ≤ 2 * k) : s (k * k + r) = (-1) ^ k := by
  unfold s; rw [Nat.sqrt_add_eq k (by omega)]

theorem S_succ (n : ℕ) : S (n + 1) = S n + s (n + 1) := by
  unfold S; rw [sum_range_succ]

theorem T_succ (n : ℕ) : T (n + 1) = T n + S (n + 1) := by
  unfold T; rw [sum_range_succ]

/-- Closed form of `S` on the block `[k², (k+1)²)`. -/
theorem S_formula : ∀ n k r : ℕ, n = k * k + r → r ≤ 2 * k →
    S n = (-1) ^ k * ((r : ℤ) + 1 - k) := by
  intro n
  induction n with
  | zero =>
    intro k r h hr
    have hr0 : r = 0 := by nlinarith
    have hk0 : k = 0 := by subst hr0; simpa using h.symm
    subst hr0; subst hk0
    simp [S, s]
  | succ n ih =>
    intro k r h hr
    rcases r with _ | r
    · -- start of a block: n + 1 = k * k, k = j + 1
      rcases k with _ | j
      · simp at h
      · have hn : n = j * j + 2 * j := by nlinarith
        rw [S_succ, ih j (2 * j) hn le_rfl]
        have : n + 1 = (j + 1) * (j + 1) + 0 := by rw [h]
        rw [this, s_eq (j + 1) 0 (by omega)]
        push_cast
        ring
    · have hn : n = k * k + r := by omega
      rw [S_succ, ih k r hn (by omega)]
      have : n + 1 = k * k + (r + 1) := by omega
      rw [this, s_eq k (r + 1) hr]
      push_cast
      ring

/-- Closed form of `2 T` on the block `[k², (k+1)²)`. -/
theorem T_formula : ∀ n k r : ℕ, n = k * k + r → r ≤ 2 * k →
    2 * T n = (-1) ^ k * (((r : ℤ) + 1) * ((r : ℤ) + 2 - 2 * k) - 2 * k) := by
  intro n
  induction n with
  | zero =>
    intro k r h hr
    have hr0 : r = 0 := by nlinarith
    have hk0 : k = 0 := by subst hr0; simpa using h.symm
    subst hr0; subst hk0
    simp [T, S, s]
  | succ n ih =>
    intro k r h hr
    rcases r with _ | r
    · rcases k with _ | j
      · simp at h
      · have hn : n = j * j + 2 * j := by nlinarith
        rw [T_succ, mul_add, ih j (2 * j) hn le_rfl, S_formula (n + 1) (j + 1) 0 (by rw [h]) (by omega)]
        push_cast
        ring
    · have hn : n = k * k + r := by omega
      rw [T_succ, mul_add, ih k r hn (by omega), S_formula (n + 1) k (r + 1) (by omega) hr]
      push_cast
      ring

theorem decomp (n : ℕ) : n = Nat.sqrt n * Nat.sqrt n + (n - Nat.sqrt n * Nat.sqrt n) ∧
    n - Nat.sqrt n * Nat.sqrt n ≤ 2 * Nat.sqrt n := by
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  constructor
  · omega
  · have : n < Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by
      simp only [Nat.succ_eq_add_one] at h2; nlinarith
    omega

theorem abs_T_le (n : ℕ) : |T n| ≤ 8 * ((n : ℤ) + 1) := by
  obtain ⟨h1, h2⟩ := decomp n
  set k := Nat.sqrt n
  set r := n - k * k
  have hT := T_formula n k r h1 h2
  have habs : |2 * T n| = |((r : ℤ) + 1) * ((r : ℤ) + 2 - 2 * k) - 2 * k| := by
    rw [hT, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hn : (n : ℤ) = k * k + r := by exact_mod_cast h1
  have hr : (r : ℤ) ≤ 2 * k := by exact_mod_cast h2
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hb : |((r : ℤ) + 1) * ((r : ℤ) + 2 - 2 * k) - 2 * k| ≤ 16 * ((n : ℤ) + 1) := by
    rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ r + 1) (by linarith : (0:ℤ) ≤ r + 2),
        mul_nonneg hk0 (by linarith : (0:ℤ) ≤ 2 * k - r), sq_nonneg ((k : ℤ) - 1),
        mul_nonneg hk0 hr0, mul_nonneg (by linarith : (0:ℤ) ≤ r + 1) (by linarith : (0:ℤ) ≤ 2 * k - r)]
  rw [abs_mul] at habs
  norm_num at habs
  linarith

theorem abs_S_le (n : ℕ) : |S n| ≤ (n : ℤ) + 1 := by
  unfold S
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [s]

/-- `S (m⁴) = (-1)^(m²) (1 - m²)`. -/
theorem S_fourth (m : ℕ) : S (m ^ 4) = (-1) ^ (m * m) * (1 - (m : ℤ) * m) := by
  rw [S_formula (m ^ 4) (m * m) 0 (by ring) (by omega)]
  push_cast; ring

end W62mo301711

namespace W62mo301711

open Finset Filter Topology

/-- Summation by parts for power series: if `B (n+1) = B n + b (n+1)` and `B 0 = b 0`, then
`∑ b n qⁿ = (1 - q) ∑ B n qⁿ`. -/
theorem sbp (b B : ℕ → ℝ) (q : ℝ) (h0 : B 0 = b 0) (hs : ∀ n, B (n + 1) = B n + b (n + 1))
    (hb : Summable fun n => b n * q ^ n) (hB : Summable fun n => B n * q ^ n) :
    ∑' n, b n * q ^ n = (1 - q) * ∑' n, B n * q ^ n := by
  have hB1 : Summable fun n => B (n + 1) * q ^ (n + 1) := (summable_nat_add_iff 1).2 hB
  have hBq : Summable fun n => q * (B n * q ^ n) := hB.mul_left q
  have e1 : ∀ n, b (n + 1) * q ^ (n + 1) = B (n + 1) * q ^ (n + 1) - q * (B n * q ^ n) := by
    intro n; rw [hs]; ring
  have hL : ∑' n, b n * q ^ n = b 0 * q ^ 0 + ∑' n, b (n + 1) * q ^ (n + 1) := hb.tsum_eq_zero_add
  have hF : ∑' n, B n * q ^ n = B 0 * q ^ 0 + ∑' n, B (n + 1) * q ^ (n + 1) := hB.tsum_eq_zero_add
  have hM : ∑' n, b (n + 1) * q ^ (n + 1) =
      ∑' n, B (n + 1) * q ^ (n + 1) - q * ∑' n, B n * q ^ n := by
    rw [← tsum_mul_left, ← hB1.tsum_sub hBq]; exact tsum_congr e1
  rw [hL, hM]
  linear_combination (-1 : ℝ) * hF - q ^ 0 * h0

theorem S_zero : S 0 = s 0 := by simp [S]
theorem T_zero : T 0 = S 0 := by simp [T]
theorem s_zero : s 0 = 1 := by simp [s]

theorem abs_s (n : ℕ) : |(s n : ℝ)| = 1 := by simp [s]

/-- The series `∑ s n qⁿ` is bounded by 8 on `[0, 1)`. -/
theorem lap_bound (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n => (s n : ℝ) * q ^ n) ∧ |∑' n, (s n : ℝ) * q ^ n| ≤ 8 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hgeo := summable_geometric_of_lt_one hq0 hq1
  have hn1 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) (q / (1 - q) ^ 2 + (1 - q)⁻¹) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
    have h0 := hasSum_geometric_of_lt_one hq0 hq1
    simpa [add_mul] using h1.add h0
  have hqn : ∀ n : ℕ, ‖q ^ n‖ = q ^ n := fun n => by
    rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg hq0]
  have hss : Summable fun n => (s n : ℝ) * q ^ n := by
    refine Summable.of_norm_bounded hgeo fun n => ?_
    rw [norm_mul, hqn, Real.norm_eq_abs, abs_s, one_mul]
  have hsS : Summable fun n => (S n : ℝ) * q ^ n := by
    refine Summable.of_norm_bounded hn1.summable fun n => ?_
    rw [norm_mul, hqn, Real.norm_eq_abs]
    have : |(S n : ℝ)| ≤ (n : ℝ) + 1 := by exact_mod_cast abs_S_le n
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hq0 n)
  have hTb : ∀ n, ‖(T n : ℝ) * q ^ n‖ ≤ 8 * (((n : ℝ) + 1) * q ^ n) := fun n => by
    rw [norm_mul, hqn, Real.norm_eq_abs, ← mul_assoc]
    have : |(T n : ℝ)| ≤ 8 * ((n : ℝ) + 1) := by exact_mod_cast abs_T_le n
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hq0 n)
  have hsT : Summable fun n => (T n : ℝ) * q ^ n :=
    Summable.of_norm_bounded (hn1.summable.mul_left 8) hTb
  have e1 := sbp (fun n => (s n : ℝ)) (fun n => (S n : ℝ)) q (by simp [S_zero])
    (fun n => by simp [S_succ]) hss hsS
  have e2 := sbp (fun n => (S n : ℝ)) (fun n => (T n : ℝ)) q (by simp [T_zero])
    (fun n => by simp [T_succ]) hsS hsT
  have hbT := tsum_of_norm_bounded (hn1.mul_left 8) hTb
  refine ⟨hss, ?_⟩
  rw [e1, e2, ← mul_assoc, abs_mul]
  have h1q : 0 < 1 - q := by linarith
  have : |(1 - q) * (1 - q)| = (1 - q) ^ 2 := by rw [abs_of_pos (by positivity)]; ring
  rw [this]
  rw [Real.norm_eq_abs] at hbT
  calc (1 - q) ^ 2 * |∑' n, (T n : ℝ) * q ^ n|
      ≤ (1 - q) ^ 2 * (8 * (q / (1 - q) ^ 2 + (1 - q)⁻¹)) :=
        mul_le_mul_of_nonneg_left hbT (by positivity)
    _ = 8 := by field_simp; ring

/-- The partial sums over `[1, N]`. -/
theorem sum_Icc (N : ℕ) : ∑ n ∈ Icc 1 N, s n = S N - 1 := by
  induction N with
  | zero => simp [S, s]
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, S_succ]; ring

end W62mo301711

open W62mo301711 Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301711_c2.main) := by
  intro h
  set a : ℕ → ℂ := fun n => ((s n : ℤ) : ℂ) with ha
  have hunit : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1 := fun n _ => by
    simp [ha, s]
  have hlap : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun y : ℝ => ∑' n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))))
      (fun y : ℝ => y ^ (-(1 / 4 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 9 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    set q := Real.exp (-y) with hqdef
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith [hy.1])
    obtain ⟨hss, hb⟩ := lap_bound q hq0 hq1
    have hterm : ∀ n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))) =
        (((s (n + 1) : ℝ) * q ^ (n + 1) : ℝ) : ℂ) := fun n => by
      rw [hqdef, ← Real.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      simp only [ha, Complex.ofReal_intCast]
      congr 2
      push_cast; ring
    have hsum : ∑' n : ℕ, a (n + 1) * Complex.exp (-(((n + 1 : ℕ) : ℂ) * (y : ℂ))) =
        ((∑' n : ℕ, (s n : ℝ) * q ^ n - 1 : ℝ) : ℂ) := by
      rw [tsum_congr hterm, ← Complex.ofReal_tsum, hss.tsum_eq_zero_add]
      simp [s_zero]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    have h1 : 1 ≤ y ^ (-(1 / 4 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2.le (by norm_num)
    have h2 : |∑' n : ℕ, (s n : ℝ) * q ^ n - 1| ≤ 9 := by
      have := abs_sub (∑' n : ℕ, (s n : ℝ) * q ^ n) 1
      rw [abs_one] at this
      linarith
    nlinarith
  have hO := h a (1 / 4) (by norm_num) hunit (by simpa using hlap)
  obtain ⟨C, hC⟩ := hO.bound
  have hev : Tendsto (fun m : ℕ => (m : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hev.eventually hC)
  set m : ℕ := M + ⌈|C|⌉₊ + 3 with hm
  have hmM : M ≤ m := by omega
  have hmC : |C| + 3 ≤ (m : ℝ) := by
    have := Nat.le_ceil |C|
    rw [hm]; push_cast; linarith
  have key := hM m hmM
  have hfl : ⌊(m : ℝ) ^ 4⌋₊ = m ^ 4 := by
    rw [show ((m : ℝ) ^ 4) = ((m ^ 4 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hrt : ((m : ℝ) ^ 4) ^ (1 / 4 : ℝ) = m := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) (by norm_num)]
  rw [hfl, hrt] at key
  have hsumc : ∑ n ∈ Finset.Icc 1 (m ^ 4), a n = ((S (m ^ 4) - 1 : ℤ) : ℂ) := by
    rw [← sum_Icc]; push_cast [ha]; rfl
  rw [hsumc, Complex.norm_intCast, Real.norm_natCast, S_fourth] at key
  have hlow : (m : ℝ) * m - 2 ≤ |(((-1) ^ (m * m) * (1 - (m : ℤ) * m) - 1 : ℤ) : ℝ)| := by
    rcases neg_one_pow_eq_or ℤ (m * m) with h1 | h1
    · rw [h1]; push_cast
      rw [abs_of_nonpos (by nlinarith)]; linarith
    · rw [h1]; push_cast
      rw [le_abs]; left; linarith
  have hCa := le_abs_self C
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp := mul_nonneg (sub_nonneg.2 (le_trans (by linarith : C + 3 ≤ |C| + 3) hmC)) hm0
  have hk := le_trans hlow key
  have hC0 := abs_nonneg C
  nlinarith
