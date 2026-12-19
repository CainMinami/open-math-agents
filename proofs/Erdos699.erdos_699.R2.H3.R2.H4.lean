import OMAReductions.R_Erdos699_erdos_699_R2_H3_R2
import Mathlib

-- Step Erdos699.erdos_699.R2.H3.R2.H4
-- Credit: @YhuiYin

/-!
For every i ≥ 35 and n ≥ 2*i+2 we give a prime in (n-i,n] or a strict
three-direction product certificate. The new step transfers bounds proved
with truncated exponent sums to the specific capped weight in H4.

The prime-window proofs and the numerical and analytic estimates below
are adapted from two merged Apache-2.0 reductions, identified at the
start of each block. The argument for H4 uses no hypothesis on a common
divisor, and there is no larger column j to choose.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/Erdos699.erdos_699.R3.lean (@goldjoshua81-dev; Chebyshev machinery from @TheLittleOne1234)
/-! ### from B3Base.lean -/
section
/-! Chebyshev-weight machinery adapted from TheLittleOne1234's proof OeisA110835.conjecture.R2.H1 (open-math-agents main). -/
open Real Finset ArithmeticFunction

namespace H4Window

/-- `T N = log N!`. -/
private noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
private def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
private noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end H4Window

namespace H4Window

/-- `g y = y log y - y`. -/
private noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
private noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end H4Window

namespace H4Window

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end H4Window

namespace H4Window

end H4Window

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace H4Window

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
private abbrev Weights := List (ℕ × ℤ)

private def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

private noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
private abbrev Runs := List (ℕ × ℕ × ℕ)

private def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

private noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end H4Window

namespace H4Window

private noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

private noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

private noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

private noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end H4Window

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace H4Window

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end H4Window

namespace H4Window

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end H4Window

namespace H4Window

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end H4Window

namespace H4Window

/-! ## Generic bootstrap rounds (Grok Bot) -/

private def LB (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S N
private def UB (U e : ℝ) : Prop := ∀ N : ℕ, S N ≤ U * N + e * Real.sqrt N

private def rt (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
private noncomputable def rr (a : ℕ) : ℝ := 1000 / (rt a : ℝ)

theorem rt_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt a := by
  unfold rt
  exact Nat.sqrt_pos.2 (by omega)

theorem rr_nonneg (a : ℕ) : 0 ≤ rr a := by unfold rr; positivity

theorem sqrt_div_le (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr a * Real.sqrt N := by
  apply sqrt_le_mul _ _ _ (rr_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := floor_le N a
  have hrt : rt a * rt a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt a := by exact_mod_cast rt_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt a : ℝ) * rt a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr a ^ 2 * N := by
    unfold rr
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt a) * (rt a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def gainR (L U : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR L U R

private noncomputable def errR (L eL eU : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr r.1 + eU * rr r.2.1) + errR L eL eU R

theorem SR_ge (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB L eL) (hUB : UB U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR L U R * N - errR L eL eU R * Real.sqrt N ≤ SR R N := by
  induction R with
  | nil => simp [gainR, errR, SR]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR, errR, SR]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := cast_div_gt N r.1
    have f2 := floor_le N r.2.1
    have q1 := sqrt_div_le N r.1 hr.1
    have q2 := sqrt_div_le N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) < r.1 := by exact_mod_cast hr.1
    have hb0 : (0 : ℝ) < r.2.1 := by exact_mod_cast (le_trans hr.1 hr.2)
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr r.1 + eU * rr r.2.1) * Real.sqrt N ≤
        S (N / r.1) - S (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

theorem absW_nonneg (W : Weights) : 0 ≤ absW W := by
  induction W with
  | nil => simp [absW]
  | cons p W ih => simp only [absW]; positivity

theorem lower_round (W : Weights) (R : Runs) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW W) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct W R Q hW0 hR1 hpt N
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ Q * S N := by
    have hL1N : (Q : ℝ) * L1 * N ≤ (K + G) * N := mul_le_mul_of_nonneg_right hL1 hN0
    have he1N : (A * (7359 / 10000 + 1) + E) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

theorem upper_round (W : Weights) (R : Runs) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR ((1, b0, Q) :: R) k ≤ fW W k)
    {K A G E U1 e1 : ℝ} (hK : KW W ≤ K) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := floor_le N b0
  have q0 := sqrt_div_le N b0 (by omega)
  have hb0R : (0 : ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by
    field_simp
  have hmain : (Q : ℝ) * S N ≤ Q * (U1 * N + e1 * Real.sqrt N) := by
    push_cast at hs
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

end H4Window
end

/-! ### from B3ChebLib.lean -/
section
/-! Erdős 699, band j ≤ 3i: infrastructure for weight systems on divisors of 13860 (Grok Bot). -/

namespace H4Window
open Real Finset

/-- Nat evaluation of a nonnegative weight list. -/
private def evN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: W, k => p.2 * (k / p.1) + evN W k

private def posW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, (p.2 : ℤ)))
private def negW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, -(p.2 : ℤ)))

theorem fW_append (A B : Weights) (k : ℕ) : fW (A ++ B) k = fW A k + fW B k := by
  induction A with
  | nil => simp [fW]
  | cons p A ih => simp only [List.cons_append, fW, ih]; ring

theorem fW_posW (L : List (ℕ × ℕ)) (k : ℕ) : fW (posW L) k = (evN L k : ℤ) := by
  induction L with
  | nil => simp [posW, fW, evN]
  | cons p L ih => simp only [posW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

theorem fW_negW (L : List (ℕ × ℕ)) (k : ℕ) : fW (negW L) k = -(evN L k : ℤ) := by
  induction L with
  | nil => simp [negW, fW, evN]
  | cons p L ih => simp only [negW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

private def mkW (A B : List (ℕ × ℕ)) : Weights := posW A ++ negW B

theorem fW_mkW (A B : List (ℕ × ℕ)) (k : ℕ) : fW (mkW A B) k = (evN A k : ℤ) - evN B k := by
  rw [mkW, fW_append, fW_posW, fW_negW]; ring

theorem KW_append (A B : Weights) : KW (A ++ B) = KW A + KW B := by
  induction A with
  | nil => simp [KW]
  | cons p A ih => simp only [List.cons_append, KW, ih]; ring

theorem absW_append (A B : Weights) : absW (A ++ B) = absW A + absW B := by
  induction A with
  | nil => simp [absW]
  | cons p A ih => simp only [List.cons_append, absW, ih]; ring

/-- Sum of a Nat weight list. -/
private def sumN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.2 + sumN L

theorem absW_mkW (A B : List (ℕ × ℕ)) : absW (mkW A B) = (sumN A + sumN B : ℕ) := by
  rw [mkW, absW_append]
  have h1 : ∀ L : List (ℕ × ℕ), absW (posW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [posW, absW, sumN]
    | cons p L ih => simp only [posW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_of_nonneg (by positivity)]
  have h2 : ∀ L : List (ℕ × ℕ), absW (negW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [negW, absW, sumN]
    | cons p L ih => simp only [negW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, h2]; push_cast; ring

/-! ### Chunked Nat loops for the kernel -/

private def loopAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => f a && loopAll f n (a + 1)

theorem loopAll_sound (f : ℕ → Bool) : ∀ (n a : ℕ), loopAll f n a = true → ∀ k, a ≤ k → k < a + n → f k = true
  | 0, a, _, k, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [loopAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact loopAll_sound f n (a + 1) h.2 k (by omega) (by omega)

/-! ### Exponent-form logarithms for 13860-smooth numbers -/

theorem log_smooth (a b c d e : ℕ) :
    Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 + d * Real.log 7 + e * Real.log 11 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

/-! ### Bounds for log 11 via `log 11 = 2 log 2 + 2 log 5 - 2 log 3 + log (1 - 1/100)` -/

theorem log11_eq : Real.log 11 = 2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 + Real.log (99 / 100) := by
  have h : (11 : ℝ) = 2 ^ 2 * 5 ^ 2 * (99 / 100) / 3 ^ 2 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log099_bounds : -(12060403 / 1200000000 : ℝ) - 1 / 9900000000 ≤ Real.log (99 / 100) ∧
    Real.log (99 / 100) ≤ -(12060403 / 1200000000 : ℝ) + 1 / 9900000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 100) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end H4Window
end

/-! ### from B3RH.lean -/
section
/-! Erdős 699, band j ≤ 3i: bootstrap rounds on divisors of 13860 (generated). -/

namespace H4Window
open Real Finset

theorem lg_2 : Real.log (2 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (2 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 0 0 0]
  push_cast; ring

theorem lg_3 : Real.log (3 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (3 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 0 0 0]
  push_cast; ring

theorem lg_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 0 0 0]
  push_cast; ring

theorem lg_5 : Real.log (5 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (5 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 0 1 0 0]
  push_cast; ring

theorem lg_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (6 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 0 0 0]
  push_cast; ring

theorem lg_7 : Real.log (7 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (7 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 0 1 0]
  push_cast; ring

theorem lg_9 : Real.log (9 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (9 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 0 0 0]
  push_cast; ring

theorem lg_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (10 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 1 0 0]
  push_cast; ring

theorem lg_11 : Real.log (11 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (11 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 0 0 1]
  push_cast; ring

theorem lg_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 0 0 0]
  push_cast; ring

theorem lg_14 : Real.log (14 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (14 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 0 1 0]
  push_cast; ring

theorem lg_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (15 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 1 0 0]
  push_cast; ring

theorem lg_18 : Real.log (18 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (18 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 0 0 0]
  push_cast; ring

theorem lg_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 1 0 0]
  push_cast; ring

theorem lg_21 : Real.log (21 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (21 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 0 1 0]
  push_cast; ring

theorem lg_22 : Real.log (22 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (22 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 0 0 1]
  push_cast; ring

theorem lg_28 : Real.log (28 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 0 1 0]
  push_cast; ring

theorem lg_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (30 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 1 0 0]
  push_cast; ring

theorem lg_33 : Real.log (33 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (33 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 0 0 1]
  push_cast; ring

theorem lg_35 : Real.log (35 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (35 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 1 1 0]
  push_cast; ring

theorem lg_36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (36 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 0 0 0]
  push_cast; ring

theorem lg_42 : Real.log (42 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (42 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 0 1 0]
  push_cast; ring

theorem lg_44 : Real.log (44 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (44 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 0 0 1]
  push_cast; ring

theorem lg_45 : Real.log (45 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (45 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 1 0 0]
  push_cast; ring

theorem lg_55 : Real.log (55 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (55 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 1 0 1]
  push_cast; ring

theorem lg_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 1 0 0]
  push_cast; ring

theorem lg_63 : Real.log (63 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (63 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 0 1 0]
  push_cast; ring

theorem lg_66 : Real.log (66 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (66 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 0 0 1]
  push_cast; ring

theorem lg_70 : Real.log (70 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (70 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 1 1 0]
  push_cast; ring

theorem lg_77 : Real.log (77 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (77 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 0 1 1]
  push_cast; ring

theorem lg_84 : Real.log (84 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (84 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 0 1 0]
  push_cast; ring

theorem lg_90 : Real.log (90 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (90 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 1 0 0]
  push_cast; ring

theorem lg_99 : Real.log (99 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (99 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 0 0 1]
  push_cast; ring

theorem lg_105 : Real.log (105 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (105 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 1 1 0]
  push_cast; ring

theorem lg_110 : Real.log (110 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (110 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 1 0 1]
  push_cast; ring

theorem lg_126 : Real.log (126 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (126 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 0 1 0]
  push_cast; ring

theorem lg_132 : Real.log (132 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (132 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 0 0 1]
  push_cast; ring

theorem lg_140 : Real.log (140 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 1 1 0]
  push_cast; ring

theorem lg_154 : Real.log (154 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (154 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 0 1 1]
  push_cast; ring

theorem lg_165 : Real.log (165 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (165 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 1 0 1]
  push_cast; ring

theorem lg_180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (180 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 1 0 0]
  push_cast; ring

theorem lg_198 : Real.log (198 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (198 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 0 0 1]
  push_cast; ring

theorem lg_210 : Real.log (210 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (210 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 1 1 0]
  push_cast; ring

theorem lg_220 : Real.log (220 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (220 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 1 0 1]
  push_cast; ring

theorem lg_231 : Real.log (231 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (231 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 0 1 1]
  push_cast; ring

theorem lg_252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (252 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 0 1 0]
  push_cast; ring

theorem lg_308 : Real.log (308 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (308 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 0 1 1]
  push_cast; ring

theorem lg_315 : Real.log (315 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (315 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 1 1 0]
  push_cast; ring

theorem lg_330 : Real.log (330 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (330 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 1 0 1]
  push_cast; ring

theorem lg_385 : Real.log (385 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (385 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 1 1 1]
  push_cast; ring

theorem lg_396 : Real.log (396 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (396 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 0 0 1]
  push_cast; ring

theorem lg_420 : Real.log (420 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 1 1 0]
  push_cast; ring

theorem lg_462 : Real.log (462 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (462 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 0 1 1]
  push_cast; ring

theorem lg_495 : Real.log (495 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (495 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 1 0 1]
  push_cast; ring

theorem lg_630 : Real.log (630 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (630 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 1 1 0]
  push_cast; ring

theorem lg_660 : Real.log (660 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (660 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 1 0 1]
  push_cast; ring

theorem lg_693 : Real.log (693 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (693 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 0 1 1]
  push_cast; ring

theorem lg_770 : Real.log (770 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (770 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 1 1 1]
  push_cast; ring

theorem lg_924 : Real.log (924 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (924 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 0 1 1]
  push_cast; ring

theorem lg_990 : Real.log (990 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (990 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 1 0 1]
  push_cast; ring

theorem lg_1155 : Real.log (1155 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1155 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 1 1 1]
  push_cast; ring

theorem lg_1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (1260 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 1 1 0]
  push_cast; ring

theorem lg_1386 : Real.log (1386 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1386 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 0 1 1]
  push_cast; ring

theorem lg_1540 : Real.log (1540 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1540 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 1 1 1]
  push_cast; ring

theorem lg_1980 : Real.log (1980 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1980 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 1 0 1]
  push_cast; ring

theorem lg_2310 : Real.log (2310 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2310 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 1 1 1]
  push_cast; ring

theorem lg_2772 : Real.log (2772 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2772 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 0 1 1]
  push_cast; ring

theorem lg_3465 : Real.log (3465 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3465 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 1 1 1]
  push_cast; ring

theorem lg_4620 : Real.log (4620 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (4620 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 1 1 1]
  push_cast; ring

theorem lg_6930 : Real.log (6930 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6930 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 1 1 1]
  push_cast; ring

theorem lg_13860 : Real.log (13860 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (13860 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 1 1 1]
  push_cast; ring

theorem log11_lo : (((2373915917999 : ℝ) / 990000000000) : ℝ) ≤ Real.log 11 := by
  rw [log11_eq]; linarith [log099_bounds.1, log2_lo', log5_lo, log3_hi]
theorem log11_hi : Real.log 11 ≤ (((2373916719109 : ℝ) / 990000000000) : ℝ) := by
  rw [log11_eq]; linarith [log099_bounds.2, log2_hi', log5_hi, log3_lo]


end H4Window
end

/-! ### from B3S_L0.lean -/
section
namespace H4Window
open Real Finset

theorem rt_1 : rt 1 = 1000 := by decide +kernel
theorem rt_10 : rt 10 = 3162 := by decide +kernel
theorem rt_13 : rt 13 = 3605 := by decide +kernel
theorem rt_14 : rt 14 = 3741 := by decide +kernel
theorem rt_15 : rt 15 = 3872 := by decide +kernel
theorem rt_17 : rt 17 = 4123 := by decide +kernel
theorem rt_19 : rt 19 = 4358 := by decide +kernel
theorem rt_20 : rt 20 = 4472 := by decide +kernel
theorem rt_21 : rt 21 = 4582 := by decide +kernel
theorem rt_23 : rt 23 = 4795 := by decide +kernel
theorem rt_24 : rt 24 = 4898 := by decide +kernel
theorem rt_28 : rt 28 = 5291 := by decide +kernel
theorem rt_29 : rt 29 = 5385 := by decide +kernel
theorem rt_31 : rt 31 = 5567 := by decide +kernel
theorem rt_35 : rt 35 = 5916 := by decide +kernel
theorem rt_36 : rt 36 = 6000 := by decide +kernel
theorem rt_40 : rt 40 = 6324 := by decide +kernel

private def L0_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 6), (14, 6), (21, 8), (33, 6), (35, 2), (36, 6), (44, 4), (45, 2), (55, 6), (60, 8), (77, 2), (84, 8), (90, 5), (126, 12), (140, 2), (154, 7), (198, 7), (210, 15), (220, 2), (315, 4), (330, 15), (462, 5), (495, 6), (693, 18), (770, 12), (924, 4), (1155, 12), (1260, 17), (1980, 19), (2772, 11), (4620, 17), (6930, 32), (13860, 9)]
private def L0_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 6), (18, 6), (20, 2), (30, 6), (42, 14), (63, 6), (66, 2), (70, 8), (99, 5), (105, 4), (110, 6), (132, 4), (165, 11), (180, 9), (231, 9), (252, 13), (385, 8), (420, 11), (630, 12), (660, 4), (990, 17), (1386, 21), (1540, 6), (2310, 26), (3465, 16)]
private def WL0 : Weights := mkW L0_p L0_n
private def RL0 : Runs := []

theorem WL0_pos : ∀ p ∈ WL0, 1 ≤ p.1 := by decide +kernel
theorem WL0_pos0 : ∀ p ∈ WL0, 0 < p.1 := by decide +kernel
theorem WL0_dvd : ∀ p ∈ WL0, p.1 ∣ 13860 := by decide +kernel
theorem WL0_mean : fW WL0 13860 = 0 := by rw [WL0, fW_mkW]; decide +kernel
theorem RL0_ok : ∀ r ∈ RL0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL0_B : ∀ r ∈ RL0, r.2.1 ≤ 1 := by decide +kernel

theorem L0_c0 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 0 = true := by decide +kernel
theorem L0_c1 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 1980 = true := by decide +kernel
theorem L0_c2 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 3960 = true := by decide +kernel
theorem L0_c3 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 5940 = true := by decide +kernel
theorem L0_c4 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 7920 = true := by decide +kernel
theorem L0_c5 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 9900 = true := by decide +kernel
theorem L0_c6 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 11880 = true := by decide +kernel
theorem L0_per : ∀ k < 13860, fW WL0 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L0_p k) (6 + evN L0_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL0, fW_mkW]
  omega

theorem L0_small : ∀ k < 1, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 := by decide +kernel
theorem L0_pt : ∀ k, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 :=
  lower_pt WL0 RL0 6 13860 1 (by norm_num) WL0_dvd WL0_mean RL0_B L0_small L0_per

set_option maxRecDepth 20000 in
theorem L0_KW : ((220883195110747 : ℝ) / 38981250000000) ≤ KW WL0 := by
  simp only [WL0, L0_p, L0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L0_abs : absW WL0 ≤ 569 := by
  rw [WL0, absW_mkW]; norm_num [sumN, L0_p, L0_n]

theorem LB_L0 : LB ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) :=
  lower_round WL0 RL0 6 13860 (by norm_num) (by norm_num) WL0_pos WL0_dvd WL0_mean RL0_ok L0_pt
    (G := 0) (E := 0) L0_KW L0_abs (fun N _ => by simp [SR, RL0])
    (by norm_num)
    (by norm_num)


end H4Window
end

/-! ### from B3S_U0.lean -/
section
namespace H4Window
open Real Finset

private def U0_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (15, 2), (22, 2), (33, 1), (35, 1), (36, 2), (55, 2), (60, 2), (90, 4), (99, 3), (126, 4), (140, 2), (154, 4), (210, 6), (220, 2), (231, 3), (330, 7), (396, 3), (495, 5), (693, 1), (770, 3), (924, 1), (1155, 2), (1260, 3), (1980, 2)]
private def U0_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 2), (20, 2), (30, 4), (45, 2), (66, 1), (70, 1), (77, 2), (105, 3), (110, 4), (132, 2), (165, 3), (180, 3), (198, 4), (252, 5), (308, 4), (385, 3), (420, 2), (462, 3), (630, 6), (660, 2), (990, 6), (1386, 1), (1540, 2), (2310, 1), (2772, 2), (3465, 3), (4620, 4), (13860, 7)]
private def WU0 : Weights := mkW U0_p U0_n
private def RU0 : Runs := []

theorem WU0_pos : ∀ p ∈ WU0, 1 ≤ p.1 := by decide +kernel
theorem WU0_pos0 : ∀ p ∈ WU0, 0 < p.1 := by decide +kernel
theorem WU0_dvd : ∀ p ∈ WU0, p.1 ∣ 13860 := by decide +kernel
theorem WU0_mean : fW WU0 13860 = 0 := by rw [WU0, fW_mkW]; decide +kernel
theorem RU0_ok : ∀ r ∈ RU0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU0_B : ∀ r ∈ RU0, r.2.1 ≤ 21 := by decide +kernel

theorem U0_c0 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 0 = true := by decide +kernel
theorem U0_c1 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 1980 = true := by decide +kernel
theorem U0_c2 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 3960 = true := by decide +kernel
theorem U0_c3 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 5940 = true := by decide +kernel
theorem U0_c4 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 7920 = true := by decide +kernel
theorem U0_c5 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 9900 = true := by decide +kernel
theorem U0_c6 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 11880 = true := by decide +kernel
theorem U0_per : ∀ k < 13860, 0 ≤ fW WU0 k := by
  intro k hk
  have key : Nat.ble (evN U0_n k) (evN U0_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU0, fW_mkW]
  omega

theorem U0_small : ∀ k < 21, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k := by decide +kernel
theorem U0_B' : ∀ r ∈ ((1, 21, 2) :: RU0 : Runs), r.2.1 ≤ 21 := by decide +kernel
theorem U0_pt : ∀ k, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k :=
  upper_pt WU0 ((1, 21, 2) :: RU0) 13860 21 (by norm_num) WU0_dvd WU0_mean U0_B' U0_small U0_per

set_option maxRecDepth 20000 in
theorem U0_KW : KW WU0 ≤ ((2500821066185807 : ℝ) / 1247400000000000) := by
  simp only [WU0, U0_p, U0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U0_abs : absW WU0 ≤ 167 := by
  rw [WU0, absW_mkW]; norm_num [sumN, U0_p, U0_n]

theorem UB_U0 : UB ((210507 : ℝ) / 200000) ((186 : ℝ) / 1) :=
  upper_round WU0 RU0 2 13860 21 (by norm_num) (by norm_num) (by norm_num) WU0_pos WU0_dvd WU0_mean RU0_ok U0_pt
    (G := 0) (E := 0) U0_KW U0_abs (fun N _ => by simp [SR, RU0])
    (by norm_num [rr, rt_21])
    (by norm_num [rr, rt_21])
    (by norm_num) (by norm_num)


end H4Window
end

/-! ### from B3S_L1.lean -/
section
namespace H4Window
open Real Finset

private def L1_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 2), (14, 2), (15, 4), (21, 6), (33, 6), (35, 4), (36, 4), (44, 2), (55, 6), (60, 4), (84, 6), (90, 4), (110, 2), (126, 8), (140, 2), (154, 6), (198, 6), (210, 12), (315, 8), (330, 6), (495, 4), (660, 2), (693, 8), (770, 6), (924, 8), (1155, 14), (1260, 2), (1540, 4), (1980, 8), (2772, 6), (4620, 6), (6930, 8), (13860, 18)]
private def L1_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 2), (18, 6), (30, 4), (42, 8), (63, 2), (66, 4), (70, 4), (99, 2), (105, 10), (132, 6), (165, 10), (180, 6), (220, 4), (231, 4), (252, 8), (385, 6), (420, 6), (630, 8), (990, 14), (1386, 14), (2310, 10), (3465, 6)]
private def WL1 : Weights := mkW L1_p L1_n
private def RL1 : Runs := [(10, 13, 4), (14, 17, 4), (15, 17, 2), (20, 29, 2), (20, 40, 2), (24, 31, 2)]

theorem WL1_pos : ∀ p ∈ WL1, 1 ≤ p.1 := by decide +kernel
theorem WL1_pos0 : ∀ p ∈ WL1, 0 < p.1 := by decide +kernel
theorem WL1_dvd : ∀ p ∈ WL1, p.1 ∣ 13860 := by decide +kernel
theorem WL1_mean : fW WL1 13860 = 0 := by rw [WL1, fW_mkW]; decide +kernel
theorem RL1_ok : ∀ r ∈ RL1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL1_B : ∀ r ∈ RL1, r.2.1 ≤ 40 := by decide +kernel

theorem L1_c0 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 0 = true := by decide +kernel
theorem L1_c1 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 1980 = true := by decide +kernel
theorem L1_c2 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 3960 = true := by decide +kernel
theorem L1_c3 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 5940 = true := by decide +kernel
theorem L1_c4 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 7920 = true := by decide +kernel
theorem L1_c5 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 9900 = true := by decide +kernel
theorem L1_c6 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 11880 = true := by decide +kernel
theorem L1_per : ∀ k < 13860, fW WL1 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L1_p k) (6 + evN L1_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL1, fW_mkW]
  omega

theorem L1_small : ∀ k < 40, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 := by decide +kernel
theorem L1_pt : ∀ k, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 :=
  lower_pt WL1 RL1 6 13860 40 (by norm_num) WL1_dvd WL1_mean RL1_B L1_small L1_per

set_option maxRecDepth 20000 in
theorem L1_KW : ((247358357375249 : ℝ) / 44550000000000) ≤ KW WL1 := by
  simp only [WL1, L1_p, L1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L1_abs : absW WL1 ≤ 380 := by
  rw [WL1, absW_mkW]; norm_num [sumN, L1_p, L1_n]

theorem LB_L1 : LB ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) :=
  lower_round WL1 RL1 6 13860 (by norm_num) (by norm_num) WL1_pos WL1_dvd WL1_mean RL1_ok L1_pt
    (G := (gainR ((944399 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RL1)) (E := (errR ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) ((186 : ℝ) / 1) RL1)) L1_KW L1_abs (SR_ge RL1 RL1_ok (L := ((944399 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((165 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L0 UB_U0)
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])


end H4Window
end

/-! ### from B3S_U1.lean -/
section
namespace H4Window
open Real Finset

private def U1_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (14, 2), (15, 2), (21, 2), (22, 2), (55, 1), (60, 2), (84, 3), (90, 2), (99, 2), (126, 5), (140, 3), (210, 7), (220, 3), (315, 2), (330, 3), (396, 5), (462, 2), (495, 4), (693, 3), (770, 4), (1155, 4), (1260, 3), (1980, 2), (6930, 2)]
private def U1_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 1), (20, 2), (28, 2), (30, 4), (35, 1), (36, 1), (42, 4), (44, 1), (45, 1), (63, 2), (70, 1), (105, 3), (110, 1), (132, 1), (154, 1), (165, 1), (198, 3), (231, 3), (252, 4), (385, 4), (420, 6), (630, 6), (660, 2), (924, 2), (990, 6), (1386, 2), (1540, 1), (2310, 2), (2772, 1), (3465, 6), (4620, 2), (13860, 10)]
private def WU1 : Weights := mkW U1_p U1_n
private def RU1 : Runs := [(13, 35, 2), (17, 36, 1), (23, 35, 1), (23, 36, 1)]

theorem WU1_pos : ∀ p ∈ WU1, 1 ≤ p.1 := by decide +kernel
theorem WU1_pos0 : ∀ p ∈ WU1, 0 < p.1 := by decide +kernel
theorem WU1_dvd : ∀ p ∈ WU1, p.1 ∣ 13860 := by decide +kernel
theorem WU1_mean : fW WU1 13860 = 0 := by rw [WU1, fW_mkW]; decide +kernel
theorem RU1_ok : ∀ r ∈ RU1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU1_B : ∀ r ∈ RU1, r.2.1 ≤ 36 := by decide +kernel

theorem U1_c0 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 0 = true := by decide +kernel
theorem U1_c1 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 1980 = true := by decide +kernel
theorem U1_c2 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 3960 = true := by decide +kernel
theorem U1_c3 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 5940 = true := by decide +kernel
theorem U1_c4 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 7920 = true := by decide +kernel
theorem U1_c5 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 9900 = true := by decide +kernel
theorem U1_c6 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 11880 = true := by decide +kernel
theorem U1_per : ∀ k < 13860, 0 ≤ fW WU1 k := by
  intro k hk
  have key : Nat.ble (evN U1_n k) (evN U1_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU1, fW_mkW]
  omega

theorem U1_small : ∀ k < 36, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k := by decide +kernel
theorem U1_B' : ∀ r ∈ ((1, 28, 2) :: RU1 : Runs), r.2.1 ≤ 36 := by decide +kernel
theorem U1_pt : ∀ k, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k :=
  upper_pt WU1 ((1, 28, 2) :: RU1) 13860 36 (by norm_num) WU1_dvd WU1_mean U1_B' U1_small U1_per

set_option maxRecDepth 20000 in
theorem U1_KW : KW WU1 ≤ ((60958668425633 : ℝ) / 28350000000000) := by
  simp only [WU1, U1_p, U1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U1_abs : absW WU1 ≤ 173 := by
  rw [WU1, absW_mkW]; norm_num [sumN, U1_p, U1_n]

theorem UB_U1 : UB ((65269 : ℝ) / 62500) ((539 : ℝ) / 1) :=
  upper_round WU1 RU1 2 13860 28 (by norm_num) (by norm_num) (by norm_num) WU1_pos WU1_dvd WU1_mean RU1_ok U1_pt
    (G := (gainR ((950833 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RU1)) (E := (errR ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) ((186 : ℝ) / 1) RU1)) U1_KW U1_abs (SR_ge RU1 RU1_ok (L := ((950833 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((339 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1 UB_U0)
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num) (by norm_num)


end H4Window
end

/-! ### from B3Luc.lean -/
section
/-! Primality certificates checked by the kernel: Lucas (7-smooth `p - 1`) and trial division. -/

namespace H4Lucas

/-- Binary modular exponentiation with fuel. -/
private def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm f (b * b % m) (e / 2) m) * b % m
    else pm f (b * b % m) (e / 2) m

theorem pm_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, b, e, m, h => by
    have ih := pm_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

private def lucOK (p a e2 e3 e5 e7 : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p - 1 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) &&
  decide (p < 2 ^ 64) && (pm 64 a (p - 1) p == 1) &&
  (pm 64 a ((p - 1) / 2) p != 1) &&
  (decide (¬ 3 ∣ p - 1) || (pm 64 a ((p - 1) / 3) p != 1)) &&
  (decide (¬ 5 ∣ p - 1) || (pm 64 a ((p - 1) / 5) p != 1)) &&
  (decide (¬ 7 ∣ p - 1) || (pm 64 a ((p - 1) / 7) p != 1))

theorem smooth_prime {q e2 e3 e5 e7 : ℕ} (hq : q.Prime) (h : q ∣ 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 (hq.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))))

theorem zmod_pow_eq_one {p a k : ℕ} (hp : 2 ≤ p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem lucOK_sound {p a e2 e3 e5 e7 : ℕ} (h : lucOK p a e2 e3 e5 e7 = true) : p.Prime := by
  simp only [lucOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hfac⟩, h64⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩ := h
  have hp2 : 2 ≤ p := by omega
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  rw [pm_eq 64 _ _ _ (hlt _ le_rfl)] at h1
  rw [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h2
  apply lucas_primality p (a : ZMod p) ((zmod_pow_eq_one hp2).2 h1)
  intro q hq hqd
  rw [Ne, zmod_pow_eq_one hp2]
  rw [hfac] at hqd
  rcases smooth_prime hq hqd with rfl | rfl | rfl | rfl
  · exact h2
  · rw [← hfac] at hqd
    rcases h3' with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h5 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h7 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h

/-- Trial division up to `√p`, checked by the kernel. -/
private def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun m => p % m != 0)

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hd => ?_⟩
  exact h m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

end H4Lucas
end

/-! ### from B3Win10.lean -/
section
/-! Erdős 699 band j ≤ 3i: a prime in (x, 10x/9] for every x ≥ 8000 (Grok Bot). -/

namespace H4Window
open Real

private def smallC10 : List ℕ := [8887, 9871, 10957, 12163, 13513, 15013, 16673, 18523, 20563, 22817, 25349, 28163, 31277, 34747, 38603, 42863, 47623, 52903, 58771, 65293, 72547, 80603, 89533, 99469, 110503, 122777, 136417, 151573, 168409, 187111, 207877, 230969, 256609, 285121, 316801, 351991, 391073, 434521, 482789, 536423, 596021, 662231, 735809, 817561, 908381]

theorem smallC10_ok : smallC10.all H4Lucas.primeB = true := by decide +kernel

theorem smallC10_prime : ∀ p ∈ smallC10, p.Prime :=
  fun p hp => H4Lucas.primeB_sound (List.all_eq_true.1 smallC10_ok p hp)

private def lucC10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1008421, 10, 2, 1, 1, 5), (1120001, 3, 8, 0, 4, 1), (1190701, 11, 2, 5, 2, 2), (1323001, 34, 3, 3, 3, 2), (1451521, 13, 9, 4, 1, 1), (1543501, 13, 2, 2, 3, 3), (1693441, 17, 8, 3, 1, 2), (1881601, 11, 9, 1, 2, 2), (2073601, 7, 10, 4, 2, 0), (2296351, 6, 1, 8, 2, 1), (2551501, 11, 2, 6, 3, 1), (2800001, 3, 7, 0, 5, 1), (3072001, 37, 13, 1, 3, 0), (3333961, 17, 3, 5, 1, 3), (3686401, 14, 14, 2, 2, 0), (4082401, 53, 5, 6, 2, 1), (4480001, 3, 10, 0, 4, 1), (4960117, 6, 2, 11, 0, 1), (5488001, 3, 7, 0, 3, 3), (5904901, 2, 2, 10, 2, 0), (6561001, 11, 3, 8, 3, 0), (7290001, 14, 4, 6, 4, 0), (7779241, 11, 3, 4, 1, 4), (8640001, 11, 9, 3, 4, 0), (9375001, 7, 3, 1, 8, 0), (10125001, 7, 3, 4, 6, 0), (11200001, 3, 9, 0, 5, 1), (12441601, 11, 11, 5, 2, 0), (13778101, 18, 2, 9, 2, 1), (15240961, 11, 8, 5, 1, 2), (16796161, 13, 9, 8, 1, 0), (18144001, 13, 8, 4, 3, 1), (20160001, 34, 9, 2, 4, 1), (22127617, 5, 10, 2, 0, 4), (24576001, 11, 16, 1, 3, 0), (27227341, 2, 2, 4, 1, 5), (30105601, 17, 13, 1, 2, 2), (33177601, 26, 14, 4, 2, 0), (35389441, 7, 18, 3, 1, 0), (39191041, 11, 9, 7, 1, 1), (41990401, 11, 8, 8, 2, 0), (45722881, 11, 8, 6, 1, 2), (50803201, 17, 9, 4, 2, 2), (56448001, 23, 10, 2, 3, 2), (62500001, 6, 5, 0, 9, 0), (66679201, 22, 5, 5, 2, 3), (73811251, 2, 1, 10, 4, 0), (82012501, 14, 2, 8, 5, 0), (90037501, 2, 2, 1, 5, 4), (100018801, 19, 4, 6, 2, 3), (111132001, 13, 5, 4, 3, 3), (122472001, 13, 6, 7, 3, 1), (135475201, 31, 12, 3, 2, 2), (150028201, 13, 3, 7, 2, 3), (162000001, 23, 7, 4, 6, 0), (179159041, 7, 14, 7, 1, 0), (196875001, 19, 3, 2, 8, 1), (217728001, 11, 10, 5, 3, 1), (240100001, 3, 5, 0, 5, 4), (265781251, 2, 1, 5, 7, 1), (294122501, 2, 2, 0, 4, 6), (322694401, 17, 8, 1, 2, 5), (355622401, 22, 9, 4, 2, 3), (393750001, 11, 4, 2, 8, 1), (432000001, 14, 10, 3, 6, 0), (478296901, 2, 2, 14, 2, 0), (529420501, 10, 2, 2, 3, 6), (588000001, 17, 8, 1, 6, 2), (653184001, 11, 10, 6, 3, 1), (725760001, 11, 11, 4, 4, 1), (800483797, 2, 2, 5, 0, 7), (889426441, 22, 3, 3, 1, 7), (984375001, 34, 3, 2, 9, 1), (1093705579, 7, 1, 13, 0, 3), (1210104001, 13, 6, 2, 3, 5), (1344252673, 5, 8, 7, 0, 4), (1492992001, 11, 14, 6, 3, 0), (1652195329, 26, 15, 1, 0, 5), (1835008001, 6, 21, 0, 3, 1), (2016000001, 23, 11, 2, 6, 1), (2239488001, 17, 13, 7, 3, 0), (2477260801, 17, 19, 3, 2, 1), (2717908993, 5, 25, 4, 0, 0), (3010560001, 26, 15, 1, 4, 2), (3333197953, 10, 7, 12, 0, 2), (3687936001, 19, 12, 1, 3, 4), (4082400001, 37, 8, 6, 5, 1), (4517721601, 11, 9, 1, 2, 6), (4941258001, 17, 4, 1, 3, 7), (5486745601, 22, 11, 7, 2, 2), (6000000001, 19, 10, 1, 9, 0), (6644531251, 3, 1, 5, 9, 1), (7318708993, 5, 8, 5, 0, 6), (8128512001, 19, 14, 4, 3, 2), (9000000001, 13, 9, 2, 9, 0), (9924365431, 12, 1, 10, 1, 5), (10886400001, 17, 11, 5, 5, 1), (12055837501, 2, 2, 9, 5, 2), (13276569601, 19, 13, 3, 2, 4), (14702763601, 43, 4, 7, 2, 5), (15946875001, 13, 3, 6, 8, 1), (17718750001, 22, 4, 4, 9, 1)]

set_option maxRecDepth 100000 in
theorem lucC10_ok : lucC10.all (fun t => H4Lucas.lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

theorem lucC10_prime : ∀ p ∈ lucC10.map (·.1), p.Prime := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact H4Lucas.lucOK_sound (List.all_eq_true.1 lucC10_ok t ht)

private def chain10 : List ℕ := smallC10 ++ lucC10.map (·.1)

theorem chain10_prime : ∀ p ∈ chain10, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact smallC10_prime p h
  · exact lucC10_prime p h

set_option maxRecDepth 100000 in
theorem chain10_chain : chainR 10 9 8000 chain10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chain10_last : 17718750001 ∈ chain10 := by decide +kernel

theorem nagura10_mid (N : ℕ) (h1 : 8000 ≤ N) (h2 : N < 17179869184) :
    ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N :=
  chainR_cover 10 9 chain10 8000 chain10_prime chain10_chain N h1 ⟨_, chain10_last, by omega⟩

theorem nagura10_large (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 17179869184 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 10 * N / 9 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := hL M
  have hUN := hU N
  have hN0 : (17179869184 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (131072 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (10 * N - 8 : ℝ) / 9 ≤ M := by
    have : 10 * N ≤ 9 * M + 8 := by omega
    have : (10 : ℝ) * N ≤ 9 * M + 8 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 10 / 9 * N := by
    have : 9 * M ≤ 10 * N := by omega
    have : (9 : ℝ) * M ≤ 10 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10541 : ℝ) / 10000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 131072 = 17 * Real.log 2 := by
    rw [show (131072 : ℝ) = 2 ^ 17 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 131072 + (s / 131072 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 131072 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 23 + s / 65536 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10541 : ℝ) / 10000) * s) * (23 + s / 65536) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ (65269 : ℝ) / 62500 * s ^ 2 + 539 * s := by rw [← hsN]; exact hUN
  have hSM : (950833 : ℝ) / 1000000 * M - 339 * ((10541 : ℝ) / 10000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((10541 : ℝ) / 10000) * s) * (23 + s / 65536)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (10 * s ^ 2 - 8 : ℝ) / 9 ≤ M := by rw [← hsN]; exact hMge
  have hss : 131072 * s ≤ s * s := by nlinarith
  nlinarith

theorem nagura10 (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 8000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_cases h : N < 17179869184
  · exact nagura10_mid N hN h
  · exact nagura10_large hL hU N (by omega)

end H4Window
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/Erdos699.erdos_699.R3.lean (@goldjoshua81-dev; Chebyshev machinery from @TheLittleOne1234)
namespace H4PrimeBounds
/-! ### A wheel-30 prime count: `7 π'(x) ≤ 2 x` for `x ≥ 300` -/

theorem not_prime_of_dvd {v p : ℕ} (hp : 1 < p) (hlt : p < v) (hd : p ∣ v) : ¬ v.Prime := by
  intro hv
  rcases (Nat.dvd_prime hv).mp hd with h | h <;> omega

theorem thirty_block (m : ℕ) :
    Nat.count (fun k => (30 * (m + 1) + k).Prime) 30 ≤ 8 := by
  rw [Nat.count_eq_card_filter_range]
  calc ((Finset.range 30).filter (fun k => (30 * (m + 1) + k).Prime)).card
      ≤ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hk30, hp⟩ := hk
        interval_cases k <;> first
          | exact absurd hp (not_prime_of_dvd (p := 2) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 3) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 5) (by norm_num) (by omega) (by omega))
          | simp
    _ = 8 := by decide

theorem thirty_step (m : ℕ) :
    Nat.primeCounting' (30 * (m + 1) + 30) ≤ Nat.primeCounting' (30 * (m + 1)) + 8 := by
  unfold Nat.primeCounting'
  rw [Nat.count_add]
  have := thirty_block m
  omega

set_option maxRecDepth 100000 in
theorem pc300 : Nat.primeCounting' 300 = 62 := by decide +kernel

theorem prime_bound27 {x : ℕ} (hx : 300 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  have base : ∀ m : ℕ, Nat.primeCounting' (30 * (m + 10)) ≤ 8 * (m + 10) - 18 := by
    intro m
    induction m with
    | zero => rw [pc300]
    | succ m ih =>
      have h := thirty_step (m + 9)
      rw [show 30 * (m + 9 + 1) + 30 = 30 * (m + 1 + 10) by ring,
        show 30 * (m + 9 + 1) = 30 * (m + 10) by ring] at h
      omega
  have h := base (x / 30 + 1 - 10)
  rw [show x / 30 + 1 - 10 + 10 = x / 30 + 1 by omega] at h
  have h' := Nat.monotone_primeCounting' (show x ≤ 30 * (x / 30 + 1) by omega)
  omega

theorem prime_bound27' {x : ℕ} (hx : 217 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  by_cases h : 300 ≤ x
  · exact prime_bound27 h
  · have := Nat.monotone_primeCounting' (show x ≤ 300 by omega)
    rw [pc300] at this
    omega

end H4PrimeBounds

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/Erdos699.erdos_699.R3.lean (@goldjoshua81-dev; Chebyshev machinery from @TheLittleOne1234)
/-! ### from B3Prim.lean -/
section
/-! Erdős 699, Chebyshev's upper bound `ψ(N) ≤ 1.105552 N + 5 (log N + 1)^2`
(weights 1, 2, 3, 5, 30), hence `log (primorial i) ≤ 1.105552 i + 5 (log i + 1)^2`. -/

namespace H4Window
open Real

private def W30p : List (ℕ × ℕ) := [(1, 1), (30, 1)]
private def W30n : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1)]
private def W30 : Weights := mkW W30p W30n

theorem W30_pos : ∀ p ∈ W30, 1 ≤ p.1 := by decide +kernel
theorem W30_pos0 : ∀ p ∈ W30, 0 < p.1 := by decide +kernel
theorem W30_dvd : ∀ p ∈ W30, p.1 ∣ 30 := by decide +kernel
theorem W30_mean : fW W30 30 = 0 := by decide +kernel
theorem W30_per : ∀ k < 30, 0 ≤ fW W30 k := by decide +kernel
theorem W30_small : ∀ k < 6, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W30 k := by decide +kernel
theorem W30_B : ∀ r ∈ ([(1, 6, 1)] : Runs), r.2.1 ≤ 6 := by decide +kernel
theorem W30_R1 : ∀ r ∈ ([(1, 6, 1)] : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel

theorem W30_pt : ∀ k, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W30 k :=
  upper_pt W30 [(1, 6, 1)] 30 6 (by norm_num) W30_dvd W30_mean W30_B W30_small W30_per

theorem W30_KW : KW W30 ≤ 921293 / 1000000 := by
  simp only [W30, W30p, W30n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, KW]
  push_cast
  rw [Real.log_one, log_30]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi]

theorem W30_abs : absW W30 = 5 := by
  rw [W30, absW_mkW]; norm_num [sumN, W30p, W30n]

theorem psi_cheb (N : ℕ) : S N ≤ (1105552 / 1000000) * N + 5 * (Real.log N + 1) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct W30 [(1, 6, 1)] W30_pos0 W30_R1 W30_pt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W30 30 (by norm_num) W30_dvd W30_pos W30_mean N hN).2
  rw [W30_abs] at hc
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKN : KW W30 * N ≤ 921293 / 1000000 * N := mul_le_mul_of_nonneg_right W30_KW hN0
  rcases Nat.lt_or_ge N 6 with h6 | h6
  · have h0 : N / 6 = 0 := Nat.div_eq_of_lt h6
    rw [h0] at hs
    have hS0 : S 0 = 0 := by simp [S]
    rw [hS0] at hs
    push_cast at hs
    have hL : 1 ≤ Real.log N + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ Real.log N + 1 by linarith)]
  · have hih := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
    have hq : 0 < N / 6 := Nat.div_pos h6 (by norm_num)
    have f0 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := floor_le N 6
    have hq0 : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := by exact_mod_cast hq
    have hlog6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log hq0 f0
    have hl6 : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlog6v : (179 / 100 : ℝ) ≤ Real.log 6 := by rw [log_6]; linarith [log2_lo', log3_lo]
    set L := Real.log N + 1 with hLdef
    set lam6 := Real.log 6 with hlam
    have hsq : (Real.log ((N / 6 : ℕ) : ℝ) + 1) ^ 2 ≤ (L - lam6) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hLl : lam6 + 1 ≤ L := by linarith
    have key : 5 * L + 5 * (L - lam6) ^ 2 ≤ 5 * L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hLl) (show (0 : ℝ) ≤ 2 * lam6 - 1 by linarith)]
    have hU : (1105552 / 1000000 : ℝ) * ((N / 6 : ℕ) : ℝ) ≤ (1105552 / 1000000) * ((N : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left f0 (by norm_num)
    push_cast at hs
    nlinarith

/-- `log (primorial i) ≤ 1.105552 i + 5 (log i + 1)^2`. -/
theorem log_primorial_le (i : ℕ) :
    Real.log (primorial i : ℝ) ≤ (1105552 / 1000000) * i + 5 * (Real.log i + 1) ^ 2 := by
  have h1 := Chebyshev.theta_le_psi (i : ℝ)
  rw [psi_nat, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h1
  exact le_trans h1 (psi_cheb i)

end H4Window
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/Erdos699.erdos_699.R3.lean (@goldjoshua81-dev; Chebyshev machinery from @TheLittleOne1234)
namespace H4PrimeBounds
open Real
theorem log_le_lin (y c : ℝ) (hy : 0 < y) (hc : 0 < c) : Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h; linarith

theorem log10_ge : 2.3025 ≤ Real.log 10 := by
  rw [H4Window.log_10]; linarith [H4Window.log2_lo', H4Window.log5_lo]

end H4PrimeBounds

namespace H4Bounds
open Finset

/-- The two alternatives in the target for one pair n,i. -/
def Certificate (n i : ℕ) : Prop :=
    (∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p+i) ∨
    (∃ K m A : ℕ, K < i ∧ m+i ≤ 3*K+1 ∧ 2*A = K*(K+1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i%q = 0 then m else
        min m (K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n+1), f (p^d)
      (n^3)^A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n)^m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A))

/-- In the absence of a certificate, any lower estimate for the capped
weight also gives a non-strict product inequality. -/
lemma restricted_gain {n i K m A : ℕ}
    (hK : K < i) (hm : m + i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (hg : ∀ p : ℕ, p.Prime → p < i →
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), if i ≤ p^d then 0 else f (p^d))
    (hbad : ¬ Certificate n i) :
    (n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) ≤
      (n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ m := by
  apply le_of_not_gt
  intro hstrict
  apply hbad
  right
  refine ⟨K, m, A, hK, hm, hA, ?_⟩
  dsimp only
  apply lt_of_lt_of_le hstrict
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  obtain ⟨hpi, hpr⟩ := mem_filter.mp hp
  apply Nat.pow_le_pow_right hpr.pos
  apply (hg p hpr (mem_range.mp hpi)).trans
  apply sum_le_sum
  intro d hd
  have hq : 1 < p^d := one_lt_pow₀ hpr.one_lt (by have := mem_Ico.mp hd; omega)
  by_cases hiq : i ≤ p^d
  · rw [if_pos hiq, if_pos hiq]
  rw [if_neg hiq, if_neg hiq]
  by_cases hr : i % p^d = 0
  · rw [if_pos hr]
    exact hf _
  rw [if_neg hr]
  exact le_min (hf _) (hf' _ hq hr)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ce9b04c0978e9495a1c9a96ac874e1ca5bec1d4a/reductions/Erdos699.erdos_699.R3.H2.R2.lean (@sezryo)
/- The lower range uses exact integer comparisons from the merged
reduction. The caps are enforced before each use of restricted_gain. -/
lemma range_prime_list (i : ℕ) :
    ((List.range i).filter fun p => decide p.Prime).toFinset = (range i).filter Nat.Prime := by
  ext p
  simp

lemma range_prime_nodup (i : ℕ) :
    ((List.range i).filter fun p => decide p.Prime).Nodup := List.nodup_range.filter _

lemma power_check {P : List ℕ} (hp : ∀ p ∈ P, p.Prime)
    (m D U : ℕ) (hD : P.length*m ≤ D) (xs : List ℕ) (n : ℕ) (hn : 0 < n) :
    ∀ a : ℕ, a ≤ n →
      U < xs.getLastD a ^ (D-P.length*m) →
      ((a :: xs).zip xs).all (fun ab =>
        decide (U * (P.map (fun p => p ^ Nat.log p (ab.2-1))).prod^m < ab.1 ^ D)) = true →
      U * (P.map (fun p => p ^ Nat.log p n)).prod^m < n^D := by
  induction xs with
  | nil =>
    intro a ha hu hnil
    change U < a ^ (D-P.length*m) at hu
    have hL : (P.map (fun p => p ^ Nat.log p n)).prod ≤ n ^ P.length := by
      clear hp hD hu hnil
      induction P with
      | nil => simp
      | cons b P ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        exact Nat.mul_le_mul (Nat.pow_log_le_self _ hn.ne') ih
    calc
      _ ≤ U * (n ^ P.length)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
      _ < n ^ (D-P.length*m) * (n ^ P.length)^m :=
        Nat.mul_lt_mul_of_pos_right (hu.trans_le (Nat.pow_le_pow_left ha _)) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hD]
  | cons b xs ih =>
    intro a ha hu hs
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases hb : b ≤ n
    · have hl : (b :: xs).getLastD a = xs.getLastD b := List.getLastD_cons
      rw [hl] at hu
      exact ih b hb hu hs.2
    have hL : (P.map (fun p => p ^ Nat.log p n)).prod ≤
        (P.map (fun p => p ^ Nat.log p (b-1))).prod := by
      clear hD ih hu hs
      induction P with
      | nil => simp
      | cons p P ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (hp p (by simp)).pos (Nat.log_mono_right (by omega)))
          (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
    exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hL m)).trans_lt
      (hs.1.trans_le (Nat.pow_le_pow_left ha _))

lemma small_size {n i m A U B W L : ℕ} (hn : 8192 ≤ n) (hi0 : 1 ≤ i) (hi : i ≤ 8192)
    (hD : 3*A ≤ i*m)
    (hU : (8192^i * i.factorial)^m ≤ U * ((8193-i)^i)^m * B * W)
    (hL : U * L^m < n ^ (i*m-3*A))
    (hbad : (n.choose i ^ m * B) * W ≤ (n^3)^A * L^m) : False := by
  have h₁ : (8193-i)*n ≤ 8192 * (n+1-i) := by
    have hmul := Nat.mul_le_mul_right (i-1) hn
    rw [Nat.mul_comm n] at hmul
    have he : (8193-i)+(i-1) = 8192 := by omega
    have he' := congrArg (· * n) he
    rw [Nat.add_mul] at he'
    omega
  have h₂ : (8193-i)^i * n^i ≤ (8192^i * i.factorial) * n.choose i := by
    rw [← mul_pow, Nat.mul_assoc]
    apply (Nat.pow_le_pow_left h₁ i).trans
    rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
  have h₃ : n^(i*m) ≤ U * ((n.choose i ^ m * B) * W) := by
    have hpos : 0 < 8193-i := by omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < ((8193-i)^i)^m)
    calc
      _ = ((8193-i)^i * n^i)^m := by rw [mul_pow, ← pow_mul n]
      _ ≤ ((8192^i * i.factorial) * n.choose i)^m := Nat.pow_le_pow_left h₂ _
      _ = (8192^i * i.factorial)^m * n.choose i ^ m := mul_pow _ _ _
      _ ≤ _ := (Nat.mul_le_mul_right (n.choose i ^ m) hU).trans (by apply le_of_eq; ring)
  have h₄ : n^(i*m) < n^(i*m) := by
    calc
      _ ≤ U * ((n^3)^A * L^m) := h₃.trans (Nat.mul_le_mul_left U hbad)
      _ = (U * L^m) * n^(3*A) := by rw [pow_mul]; ring
      _ < n ^ (i*m-3*A) * n^(3*A) :=
        Nat.mul_lt_mul_of_pos_right hL (Nat.pow_pos (by omega))
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hD]
  exact lt_irrefl _ h₄

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma low_certificates (i : ℕ) (h1 : 35 ≤ i) (h2 : i ≤ 239) :
  let good (r : ℕ × ℕ × List ℕ) : Bool :=
    let i := r.1
    let U := 2 ^ r.2.1
    let xs := r.2.2
    let K := 2*i/3
    let m := 3*K+1-i
    let A := K*(K+1)/2
    let D := i*m-3*A
    let P := (List.range i).filter (fun p => decide p.Prime)
    let f (q : ℕ) := if i%q = 0 then m else
      min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
    let B := (P.map (fun p => p ^ g p)).prod
    let L (x : ℕ) := (P.map (fun p => p ^ Nat.log p x)).prod
    decide (3*A + P.length*m ≤ i*m) &&
    decide ((8192^i * i.factorial)^m ≤
      U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A)) &&
    decide (U < xs.getLastD 8192 ^ (D-P.length*m)) &&
    ((8192 :: xs).zip xs).all (fun ab => decide (U * L (ab.2-1)^m < ab.1 ^ D))

  ∃ (u : ℕ) (xs : List ℕ), good (i,u,xs) = true := by
  intro good
  let data : List (ℕ × ℕ × List ℕ) := [
    (35, 515, [15625, 24389, 29791, 32768, 59049, 117649, 262144, 531441, 923521, 1771561, 4194304, 8388608, 20511149, 40353607, 62748517, 148035889, 410338673, 887503681, 1977326743, 6103515625, 16983563041, 31381059609, 96889010407, 285311670611, 847288609443, 1801152661463, 4398046511104, 8796093022208]),
    (36, 554, [16807, 29791, 78125, 177147, 531441, 1419857, 4826809, 8388608]),
    (37, 732, [16807, 29791, 78125, 177147, 531441, 1594323, 2097152]),
    (38, 622, [15625, 28561, 50653, 83521, 130321, 279841, 707281, 1594323, 2476099, 4826809, 9765625, 24137569, 47045881, 69343957, 148035889, 410338673, 887503681, 2357947691, 6103515625, 16983563041, 31381059609, 94931877133, 285311670611, 847288609443, 2015993900449, 4398046511104, 14507145975869, 34271896307633, 95367431640625, 281474976710656]),
    (39, 742, [16807, 29791, 59049, 130321, 279841, 823543, 1874161, 4826809, 19487171, 48828125, 148035889, 268435456]),
    (40, 777, [19683, 50653, 130321, 390625, 1048576]),
    (41, 1006, [19683, 50653, 130321, 390625, 524288]),
    (42, 856, [16807, 29791, 68921, 130321, 279841, 823543, 1874161, 4782969, 19487171, 48828125, 134217728, 536870912, 1073741824]),
    (43, 1064, [16807, 29791, 65536, 130321, 279841, 823543, 1953125, 4826809, 19487171, 62748517, 67108864]),
    (44, 923, [15625, 28561, 59049, 79507, 117649, 161051, 279841, 707281, 1771561, 2825761, 4782969, 6436343, 16777216, 40353607, 69343957, 147008443, 282475249, 594823321, 1162261467, 2565726409, 6321363049, 16983563041, 30517578125, 94931877133, 194754273881, 322687697779, 678223072849, 1792160394037, 4398046511104, 8796093022208, 22876792454961, 35184372088832, 95367431640625, 302875106592253, 582622237229761, 1125899906842624, 3937376385699289, 12200509765705829, 25408476896404831, 51185893014090757, 168377826559400929, 505447028499293771, 929293739471222707, 3909821048582988049, 4611686018427387904]),
    (45, 1037, [16807, 29791, 68921, 117649, 262144, 707281, 1874161, 3418801, 6436343, 20511149, 62748517, 148035889, 410338673, 1162261467, 4294967296, 16983563041, 17179869184]),
    (46, 1085, [19683, 50653, 83521, 161051, 390625, 1419857, 3418801, 14348907, 33554432]),
    (47, 1384, [19683, 50653, 83521, 161051, 524288, 1874161, 4194304]),
    (48, 1222, [16807, 29791, 68921, 103823, 161051, 371293, 923521, 2097152, 4826809, 9765625, 28629151, 69343957, 214358881, 594823321, 2357947691, 6975757441, 17249876309, 78310985281, 274877906944]),
    (49, 1391, [16807, 29791, 68921, 117649, 177147, 390625, 1048576, 2825761, 5764801, 20511149, 67108864, 229345007, 536870912]),
    (50, 1356, [24389, 78125, 161051, 707281, 2097152]),
    (51, 1523, [28561, 79507, 262144]),
    (52, 1578, [28561, 65536]),
    (53, 1904, [28561, 65536]),
    (54, 1706, [24389, 79507, 177147, 524288]),
    (55, 1813, [28561, 83521, 131072]),
    (56, 1921, [29791, 32768]),
    (57, 2110, [16384]),
    (58, 2186, []),
    (59, 2584, [16384]),
    (60, 2352, [29791, 32768]),
    (61, 2671, [29791, 32768]),
    (62, 2484, [28561, 103823, 262144]),
    (63, 2706, [29791, 65536]),
    (64, 2805, [29791, 32768]),
    (65, 2969, [16384]),
    (66, 3136, []),
    (67, 3477, [16384]),
    (68, 3248, [29791, 32768]),
    (69, 3513, [16384]),
    (70, 3586, []),
    (71, 4057, [16384]),
    (72, 3783, [32768]),
    (73, 4165, [29791, 32768]),
    (74, 3929, [29791, 65536]),
    (75, 4205, [29791, 65536]),
    (76, 4292, [29791, 32768]),
    (77, 4592, [16384]),
    (78, 4798, [16384]),
    (79, 5210, [16384]),
    (80, 4913, [32768]),
    (81, 5251, [16384]),
    (82, 5217, []),
    (83, 5834, [16384]),
    (84, 5539, [16384]),
    (85, 5726, [16384]),
    (86, 5999, [16384]),
    (87, 6397, []),
    (88, 6520, []),
    (89, 7162, []),
    (90, 6819, [16384]),
    (91, 7004, []),
    (92, 7257, []),
    (93, 7646, []),
    (94, 7767, []),
    (95, 8153, []),
    (96, 8418, []),
    (97, 8951, []),
    (98, 8628, []),
    (99, 8999, []),
    (100, 9073, []),
    (101, 9809, []),
    (102, 9481, []),
    (103, 10071, []),
    (104, 9767, []),
    (105, 10141, []),
    (106, 10240, []),
    (107, 11079, []),
    (108, 10717, []),
    (109, 11352, [16384]),
    (110, 11020, [16384]),
    (111, 11550, [16384]),
    (112, 11685, [16384]),
    (113, 12553, [16384]),
    (114, 12198, [16384]),
    (115, 12477, [16384]),
    (116, 12851, [16384]),
    (117, 13339, [16384]),
    (118, 13466, []),
    (119, 13962, []),
    (120, 14222, []),
    (121, 14671, []),
    (122, 14692, []),
    (123, 15319, []),
    (124, 15460, []),
    (125, 16180, []),
    (126, 16300, []),
    (127, 17003, []),
    (128, 16647, []),
    (129, 17173, []),
    (130, 17341, []),
    (131, 18392, []),
    (132, 17912, []),
    (133, 18192, []),
    (134, 18620, []),
    (135, 19139, []),
    (136, 19326, []),
    (137, 20442, []),
    (138, 20017, []),
    (139, 20818, []),
    (140, 20308, []),
    (141, 20977, []),
    (142, 21195, []),
    (143, 21953, []),
    (144, 22433, []),
    (145, 22732, []),
    (146, 23238, []),
    (147, 23953, []),
    (148, 24122, []),
    (149, 25397, []),
    (150, 24900, []),
    (151, 25794, []),
    (152, 25361, []),
    (153, 26097, []),
    (154, 26290, []),
    (155, 26963, []),
    (156, 27458, []),
    (157, 28326, []),
    (158, 27799, []),
    (159, 28666, []),
    (160, 28860, []),
    (161, 29668, []),
    (162, 30272, []),
    (163, 31227, []),
    (164, 30686, []),
    (165, 31455, []),
    (166, 31660, []),
    (167, 33139, []),
    (168, 32505, []),
    (169, 33199, []),
    (170, 33263, []),
    (171, 34103, []),
    (172, 34276, []),
    (173, 35769, []),
    (174, 35239, []),
    (175, 35584, []),
    (176, 36248, []),
    (177, 37163, []),
    (178, 37383, []),
    (179, 38988, []),
    (180, 38291, []),
    (181, 39366, []),
    (182, 38843, []),
    (183, 39828, []),
    (184, 40118, []),
    (185, 41086, []),
    (186, 41892, []),
    (187, 42408, []),
    (188, 43120, []),
    (189, 43955, []),
    (190, 44086, []),
    (191, 45677, []),
    (192, 44981, []),
    (193, 46129, []),
    (194, 45487, []),
    (195, 46424, []),
    (196, 46605, []),
    (197, 48330, []),
    (198, 47653, []),
    (199, 48841, []),
    (200, 48183, []),
    (201, 49315, []),
    (202, 49635, []),
    (203, 50826, []),
    (204, 51712, []),
    (205, 52222, []),
    (206, 53135, []),
    (207, 54288, []),
    (208, 54550, []),
    (209, 55662, []),
    (210, 56340, []),
    (211, 57474, []),
    (212, 56672, []),
    (213, 57890, []),
    (214, 58182, []),
    (215, 59387, []),
    (216, 60292, []),
    (217, 60820, []),
    (218, 61764, []),
    (219, 63092, []),
    (220, 63393, []),
    (221, 64645, []),
    (222, 65652, []),
    (223, 66950, []),
    (224, 66180, []),
    (225, 67198, []),
    (226, 67414, []),
    (227, 69524, []),
    (228, 68762, []),
    (229, 70193, []),
    (230, 69478, []),
    (231, 70620, []),
    (232, 70926, []),
    (233, 73003, []),
    (234, 72133, []),
    (235, 72654, []),
    (236, 73653, []),
    (237, 75102, []),
    (238, 75488, []),
    (239, 77717, [])]
  have hall : data.all good = true := by
    unfold data good
    decide +kernel
  have hidx : data.map Prod.fst = List.range' 35 205 := by
    unfold data
    decide +kernel
  have hi : i ∈ data.map Prod.fst := by
    rw [hidx, List.mem_range'_1]
    omega
  obtain ⟨⟨j,u,xs⟩,hj,hji⟩ := List.mem_map.mp hi
  change j = i at hji
  subst j
  exact ⟨u,xs,List.all_eq_true.mp hall _ hj⟩

lemma low_conclusion (n i : ℕ) (hi : 35 ≤ i) (hu : i ≤ 239) (hn : 8192 ≤ n)
    (hni : 2*i+2 ≤ n) :
    Certificate n i := by
  obtain ⟨u,xs,hok⟩ := low_certificates i hi hu
  let U := 2 ^ u
  let K := 2*i/3
  let m := 3*K+1-i
  let A := K*(K+1)/2
  let D := i*m-3*A
  let P := (List.range i).filter (fun p => decide p.Prime)
  let f (q : ℕ) := if i%q = 0 then m else
    min m (K/q*(3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
  let g (p : ℕ) := ((List.range' 1 (Nat.log p (i-1))).map (fun d => f (p^d))).sum
  let B := (P.map (fun p => p ^ g p)).prod
  let L (x : ℕ) := (P.map (fun p => p ^ Nat.log p x)).prod
  change (decide (3*A + P.length*m ≤ i*m) &&
    decide ((8192^i * i.factorial)^m ≤
      U * ((8193-i)^i)^m * B * (K.superFactorial^3 * 4^A)) &&
    decide (U < xs.getLastD 8192 ^ (D-P.length*m)) &&
    ((8192 :: xs).zip xs).all (fun ab => decide (U * L (ab.2-1)^m < ab.1 ^ D))) = true at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hD,hU⟩,hfar⟩,hchecks⟩ := hok
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have hL : U * L n^m < n^D :=
    power_check hP m D U (by unfold D; omega) xs n (by omega) 8192 hn hfar hchecks
  by_contra hbad
  have hf : ∀ q, f q ≤ m := by
    intro q
    unfold f
    split
    · exact le_rfl
    · exact min_le_left _ _
  have hg (p : ℕ) (_ : p.Prime) (_ : p < i) :
      g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), if i ≤ p^d then 0 else f (p^d) := by
    unfold g
    rw [← List.sum_toFinset (fun d => f (p^d)) (List.nodup_range' 1 (by decide)), List.toFinset_range'_1,
      Nat.add_comm 1 (Nat.log p (i-1))]
    have hl : Nat.log p (i-1) ≤ Nat.log p n := Nat.log_mono_right (by omega)
    calc
      _ = ∑ d ∈ Ico 1 (Nat.log p (i-1)+1), (if i ≤ p^d then 0 else f (p^d)) := by
        apply sum_congr rfl
        intro d hd
        have hd' : d ≤ Nat.log p (i-1) := Nat.le_of_lt_succ (mem_Ico.mp hd).2
        have hpow := Nat.pow_le_of_le_log (by omega : i-1 ≠ 0) hd'
        rw [if_neg (by omega : ¬ i ≤ p^d)]
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro d hd
        simp only [mem_Ico] at hd ⊢
        omega
  have he : 2 ∣ K*(K+1) := by
    by_cases h : 2 ∣ K
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (by omega) _
  have hA : 2*A = K*(K+1) := Nat.mul_div_cancel' he
  have hg' := restricted_gain (n := n) (by unfold K; omega : K < i)
    (by unfold m K; omega : m + i ≤ 3*K+1) hA f g hf
    (by intro q _ h; unfold f; rw [if_neg h]; exact min_le_right _ _) hg hbad
  rw [← range_prime_list i, List.prod_toFinset _ (range_prime_nodup i),
    List.prod_toFinset _ (range_prime_nodup i)] at hg'
  exact small_size hn (by omega : 1 ≤ i) (by omega) (by omega : 3*A ≤ i*m) hU hL hg'

lemma carry_block_floor {s p : ℕ} (hp : 2 ≤ p) (hps : p ≤ 2*s) :
    s ≤ 2*s / p * (p - 1) := by
  have hq : 1 ≤ 2*s / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrem := Nat.mod_lt (2*s) (show 0 < p by omega)
  have h := Nat.mod_add_div (2*s) p
  suffices hh : ∀ u : ℕ, 1 ≤ u → 2*s < p*u+p → s ≤ u*(p-1) from
    hh (2*s / p) hq (by omega)
  intro u hu hlt
  have h' : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  have ht := Nat.mul_le_mul_right (p-2) hu
  have ha : u * (p-1) + u = u*p := by
    simpa [Nat.mul_add] using congrArg (u * ·) h'
  have h₂ : u * (p-2) + 2*u = u*p := by
    have hu' := congrArg (u * ·) (Nat.sub_add_cancel (show 2 ≤ p by omega))
    simpa [Nat.mul_add, Nat.mul_comm 2 u] using hu'
  rw [Nat.one_mul] at ht
  rw [Nat.mul_comm p u] at hlt
  omega

lemma first_digits {n i s : ℕ} (hni : 2*i+2 ≤ n)
    (hsi : 2*s < i) (his : i ≤ 3*s+1)
    (hbad : ¬ Certificate n i) :
    (n.choose i ^ (3*s) *
      (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3))^s) *
      ((2*s).superFactorial ^ 3 * 4 ^ (s*(2*s+1))) ≤
      (n ^ 3) ^ (s*(2*s+1)) *
       (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ^ (3*s) := by
  let f (q : ℕ) := if q < i then (if q ≤ 2*s then 1 else 3) * s else 0
  have hf : ∀ q, f q ≤ 3*s := by
    intro q
    unfold f
    split_ifs <;> omega
  have hf' (q : ℕ) (hq : 1 < q) (_ : i%q ≠ 0) :
      f q ≤ 2*s/q * (3*(q-1)-(q-1+i%q)) + (3*(2*s%q)-(q-1+i%q)) := by
    unfold f
    by_cases hqi : q < i
    · rw [if_pos hqi]
      by_cases hqs : q ≤ 2*s
      · rw [if_pos hqs, Nat.one_mul]
        apply (carry_block_floor hq hqs).trans
        apply le_add_right
        apply Nat.mul_le_mul_left
        have := Nat.mod_lt i (by omega : 0 < q)
        omega
      · rw [if_neg hqs, Nat.mod_eq_of_lt (by omega : 2*s < q),
          Nat.mod_eq_sub_mod (by omega : q ≤ i)]
        have h := Nat.mod_le (i-q) q
        omega
    · rw [if_neg hqi]
      exact Nat.zero_le _
  have hg (p : ℕ) (hp : p.Prime) (hpi : p < i) :
      f p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), if i ≤ p^d then 0 else f (p^d) := by
    have hlog := Nat.log_pos hp.one_lt (by omega : p ≤ n)
    have hm : 1 ∈ Ico 1 (Nat.log p n+1) := mem_Ico.mpr (by omega)
    simpa only [pow_one, if_neg (not_le.mpr hpi)] using
      single_le_sum (f := fun d : ℕ => if i ≤ p^d then 0 else f (p^d))
        (fun _ _ => Nat.zero_le _) hm
  have H := restricted_gain (n := n) hsi (by omega : 3*s+i ≤ 3*(2*s)+1)
    (by ring : 2*(s*(2*s+1)) = (2*s)*(2*s+1)) f f hf hf' hg hbad
  have he : (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3))^s =
      ∏ p ∈ (range i).filter Nat.Prime, p ^ f p := by
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    have hip := mem_range.mp (mem_filter.mp hp).1
    unfold f
    rw [if_pos hip, pow_mul]
  rw [he]
  exact H

open Real

lemma sf_pos (k : ℕ) : 0 < k.superFactorial := by
  rw [← Nat.prod_range_succ_factorial]
  exact prod_pos fun k _ => Nat.factorial_pos k

/-- Summation by parts, keeping just the linear loss in the logarithm
of the factorial. -/
lemma log_sf_lower (k : ℕ) :
    (k : ℝ) * (k+1) / 2 * (log k - 3/2) ≤ log (k.superFactorial : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hfact : ((k+1 : ℕ) : ℝ) * log (k+1 : ℕ) - (k+1 : ℕ) ≤
        log ((k+1).factorial : ℝ) := H4Window.T_ge (k+1)
    have hadj : (k : ℝ) * (log (k+1) - log k) ≤ 1 := by
      by_cases hk : k = 0
      · simp [hk]
      have hk' : (0 : ℝ) < k := by positivity
      have h := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ)+1) / k by positivity)
      rw [Real.log_div (by positivity) hk'.ne'] at h
      rw [mul_comm, ← le_div_iff₀ hk']
      exact h.trans (by field_simp; linarith)
    rw [Nat.superFactorial_succ, Nat.cast_mul, Real.log_mul
      (by exact_mod_cast (Nat.factorial_pos (k+1)).ne') (by exact_mod_cast (sf_pos k).ne')]
    push_cast at hfact ⊢
    have h := mul_le_mul_of_nonneg_left hadj (by positivity : 0 ≤ (k : ℝ)+1)
    linarith only [h, ih, hfact]

lemma cap_at_i {n i : ℕ} (hn : 0 < n) :
    (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n) ≤ n ^ Nat.primeCounting' i := by
  change _ ≤ n ^ Nat.count Nat.Prime i
  rw [Nat.count_eq_card_filter_range, ← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => Nat.pow_log_le_self p hn.ne'

lemma cap_positive (n i : ℕ) :
    0 < ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

lemma weight_positive (s i : ℕ) :
    0 < ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

lemma weighted_log {n i s : ℕ} (hs : 0 < s) (hsi : 2*s < i) (his : i ≤ 3*s+1)
    (hni : 2*i+2 ≤ n)
    (hbad : ¬ Certificate n i) :
    log (n.choose i : ℝ) ≤
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 +
      (2*(s:ℝ)+1) * (log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2) := by
  let L := ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)
  have hC : (0:ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ n)
  have hW : (0:ℝ) < (2*s).superFactorial := by exact_mod_cast sf_pos _
  have hL : 0 < L := cap_positive n i
  have hQ : 0 < Q := weight_positive s i
  have hn : 0 < n := by omega
  have hcast : ((n.choose i : ℝ) ^ (3*s) * (Q:ℝ)^s) *
      (((2*s).superFactorial : ℝ) ^ 3 * 4 ^ (s*(2*s+1))) ≤
      ((n : ℝ)^3) ^ (s*(2*s+1)) * (L:ℝ)^(3*s) :=
    by exact_mod_cast first_digits hni hsi his hbad
  have h := log_le_log (by positivity) hcast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow, show (4 : ℝ) = 2^2 by norm_num] at h
  have hl := log_sf_lower (2*s)
  push_cast at h hl
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3*s by positivity)
  linarith only [h, hl]

lemma medium_choose_lower {n i : ℕ} (hi : 240 ≤ i) (hn : 128*i ≤ n) :
    (i:ℝ) * (log n - log i + 0.976) ≤ log (n.choose i : ℝ) := by
  have hI : (240 : ℝ) ≤ i := by exact_mod_cast hi
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT : log (i.factorial : ℝ) ≤ (i : ℝ) * log i - i + log i / 2 + 1 :=
    H4Window.T_le i (by omega)
  have hlog : log i / 2 + 1 ≤ (0.016 : ℝ) * i := by
    have h := H4PrimeBounds.log_le_lin i (2^8) (by linarith) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hI, H4Window.log2_hi']
  have h₁ : (127/128 : ℝ) * n ≤ (↑(n+1-i) : ℝ) := by
    have h₁' : 127*n ≤ 128*(n+1-i) := by omega
    have h₁'' : (127 : ℝ)*n ≤ 128*↑(n+1-i : ℕ) := by exact_mod_cast h₁'
    linarith only [h₁'']
  have h₂ : ((127/128 : ℝ) * n)^i ≤ (i.factorial : ℝ) * (n.choose i : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) h₁ i).trans
    have h := Nat.pow_sub_le_descFactorial n i
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  have h := log_le_log (by positivity) h₂
  have hc : 0 < n.choose i := Nat.choose_pos (by omega)
  have hf := Nat.factorial_pos i
  rw [log_pow, log_mul (by norm_num) hN.ne', log_mul (by positivity) (by positivity)] at h
  have h₃ : (-0.008 : ℝ) ≤ log (127/128) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (127/128)⁻¹)
    rw [log_inv] at h
    linarith
  linarith only [h, hT, hlog, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i)]

lemma log_choose_lower {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) :
    (i:ℝ) * (log n - log i + 0.893) ≤ log (n.choose i : ℝ) := by
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT : log (i.factorial : ℝ) ≤ (i : ℝ) * log i - i + log i / 2 + 1 :=
    H4Window.T_le i (by omega)
  have hlog : log i / 2 + 1 ≤ (0.001 : ℝ) * i := by
    have h := H4PrimeBounds.log_le_lin i (2^14) (by linarith) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hI, H4Window.log2_hi']
  have h₁ : (0.9 : ℝ) * n ≤ (↑(n+1-i) : ℝ) := by
    have h₁' : 9*n ≤ 10*(n+1-i) := by omega
    have h₁'' : (9 : ℝ)*n ≤ 10*↑(n+1-i : ℕ) := by exact_mod_cast h₁'
    linarith only [h₁'']
  have h₂ : ((0.9 : ℝ) * n)^i ≤ (i.factorial : ℝ) * (n.choose i : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) h₁ i).trans
    have h := Nat.pow_sub_le_descFactorial n i
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    exact_mod_cast h
  have h := log_le_log (by positivity) h₂
  have hc : 0 < n.choose i := Nat.choose_pos (by omega)
  have hf := Nat.factorial_pos i
  rw [log_pow, log_mul (by norm_num) hN.ne', log_mul (by positivity) (by positivity)] at h
  have h₃ : (-0.106 : ℝ) ≤ log 0.9 := by
    rw [show (0.9 : ℝ) = 3^2/(2*5) by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith only [H4Window.log3_lo, H4Window.log2_hi', H4Window.log5_hi]
  linarith only [h, hT, hlog, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) i)]

lemma medium_comparison {n i s : ℕ} (hi : 240 ≤ i) (hn : 128*i ≤ n)
    (his : i ≤ 3*s+1) (hsi : 3*s ≤ i+1) (hni : 2*i+2 ≤ n)
    (hbad : ¬ Certificate n i) :
    (i:ℝ) * (0.3263 * (log n - log i) + 0.0004) <
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 := by
  have h₁ := weighted_log (by omega) (by omega) his hni hbad
  have h₂ := medium_choose_lower hi hn
  have hI : (240 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs' : (i:ℝ) ≤ 3*s+1 := by exact_mod_cast his
  have hs'' : 3*(s:ℝ) ≤ i+1 := by exact_mod_cast hsi
  have h₃ : log i - log (2*s : ℝ) ≤ 0.410 := by
    have h := H4PrimeBounds.log_le_lin i (3*s) (by linarith) (by positivity)
    rw [log_mul (by norm_num) hs.ne'] at h
    have hq : (i:ℝ) / (3*s) ≤ 1.0042 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [log_mul (by norm_num) hs.ne']
    linarith only [hq, h, H4Window.log2_lo', H4Window.log3_hi]
  have h₄ : 2*(s:ℝ)+1 ≤ 0.6737 * i := by linarith
  have hlo : 0 ≤ log n - log i :=
    sub_nonneg.mpr (H4Window.log_nat_mono (by omega))
  have hu : log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2 ≤ log n - log i + 1.448 := by
    linarith only [h₃, H4Window.log2_lo']
  have h₅ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(s:ℝ)+1)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ log n - log i + 1.448)
  linarith only [h₁, h₂, h₅, h₆, hI, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hlo]

lemma grid_comparison {n i s : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n)
    (his : i ≤ 3*s+1) (hsi : 3*s ≤ i+1) (hni : 2*i+2 ≤ n)
    (hbad : ¬ Certificate n i) :
    (i:ℝ) * (0.333 * (log n - log i) - 0.075) <
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 := by
  have h₁ := weighted_log (by omega) (by omega) his hni hbad
  have h₂ := log_choose_lower hi hn
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hs : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs' : (i:ℝ) ≤ 3*s+1 := by exact_mod_cast his
  have hs'' : 3*(s:ℝ) ≤ i+1 := by exact_mod_cast hsi
  have h₃ : log i - log (2*s : ℝ) ≤ 0.406 := by
    have h := H4PrimeBounds.log_le_lin i (3*s) (by linarith) (by positivity)
    rw [log_mul (by norm_num) hs.ne'] at h
    have hq : (i:ℝ) / (3*s) ≤ 1.0001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [log_mul (by norm_num) hs.ne']
    linarith only [hq, h, H4Window.log2_lo', H4Window.log3_hi]
  have h₄ : 2*(s:ℝ)+1 ≤ 0.6668 * i := by linarith
  have hlo : 0 ≤ log n - log i :=
    sub_nonneg.mpr (H4Window.log_nat_mono (by omega))
  have hu : log n - log (2*s : ℝ) + 3/2 - 2/3 * log 2 ≤ log n - log i + 1.445 := by
    linarith only [h₃, H4Window.log2_lo']
  have h₅ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*(s:ℝ)+1)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (by linarith : 0 ≤ log n - log i + 1.445)
  linarith only [h₁, h₂, h₅, h₆, hI, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hlo]

/-- Divide the full prime-power product by the weights already recovered
in the blocks. A prime above the square root has only its first level. -/
lemma cap_sqrt {n i s : ℕ} (hn : 0 < n) (hsi : 2*s < i) :
    (∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n)^3 ≤
      (n ^ Nat.primeCounting' (Nat.sqrt n + 1))^3 *
      (∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)) *
      primorial (2*s) ^ 2 := by
  let S := (range i).filter Nat.Prime
  let b := Nat.sqrt n + 1
  let a (p : ℕ) := if p < b then n else 1
  let d (p : ℕ) := if p ≤ 2*s then p else 1
  have ha : ∏ p ∈ S, a p ≤ n ^ Nat.primeCounting' b := by
    unfold a
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right hn
    change _ ≤ Nat.count Nat.Prime b
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2⟩
  have hd : ∏ p ∈ S, d p = primorial (2*s) := by
    unfold d
    rw [← prod_filter]
    change _ = ∏ p ∈ (range (2*s+1)).filter Nat.Prime, p
    apply prod_congr _ (by intros; rfl)
    ext p
    simp only [S, mem_filter, mem_range]
    grind
  rw [← hd]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha 3)))
  rw [← prod_pow, ← prod_pow, ← prod_pow]
  change (∏ p ∈ S, (p ^ Nat.log p n)^3) ≤
    (∏ p ∈ S, a p ^ 3) * (∏ p ∈ S, p ^ (if p ≤ 2*s then 1 else 3)) * ∏ p ∈ S, d p ^ 2
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have hp0 := hp'.pos
  by_cases hpb : p < b
  · have h : (p ^ Nat.log p n)^3 ≤ n^3 := Nat.pow_le_pow_left (Nat.pow_log_le_self _ hn.ne') _
    unfold a d
    rw [if_pos hpb]
    exact h.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by split <;> positivity)))
  · have hs : n < p^2 := Nat.sqrt_lt'.mp (show Nat.sqrt n < p by unfold b at hpb; omega)
    have hl : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hs
    have h : (p ^ Nat.log p n)^3 ≤ p^3 :=
      Nat.pow_le_pow_left ((Nat.pow_le_pow_right hp0 (by omega : Nat.log p n ≤ 1)).trans_eq
        (pow_one _)) _
    unfold a d
    rw [if_neg hpb, one_pow, one_mul]
    split <;> exact h.trans_eq (by ring)

lemma near_cost {n i s : ℕ} (hn : 0 < n) (hsi : 2*s < i) :
    log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ) / 3 ≤
    (Nat.primeCounting' (Nat.sqrt n + 1) : ℝ) * log n + 2/3 * log (primorial (2*s) : ℝ) := by
  let L := ∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3)
  have hL : 0 < L := cap_positive n i
  have hQ : 0 < Q := weight_positive s i
  have hP := primorial_pos (2*s)
  have hc : (L : ℝ)^3 ≤ ((n:ℝ)^Nat.primeCounting' (Nat.sqrt n+1))^3 *
      (Q:ℝ) * (primorial (2*s) : ℝ)^2 := by exact_mod_cast cap_sqrt hn hsi
  have h := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  push_cast at h
  linarith only [h]

open Real

lemma pi_trivial (x : ℕ) : Nat.primeCounting x ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h : Nat.primesLE x ⊆ Icc 1 x := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h₂.pos, h₁⟩
  simpa using card_le_card h

lemma pc_step (x : ℕ) :
    (Nat.primeCounting (x+1) : ℝ) * log (x+1) - log (primorial (x+1) : ℝ) =
    (Nat.primeCounting x : ℝ) * log (x+1) - log (primorial x : ℝ) := by
  have hprim : primorial (x+1) = primorial x * (if (x+1).Prime then x+1 else 1) := by
    simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have hpc : Nat.primeCounting (x+1) =
      Nat.primeCounting x + (if (x+1).Prime then 1 else 0) := by
    exact Nat.count_succ Nat.Prime (x+1)
  rw [hprim, hpc]
  split_ifs
  · push_cast
    rw [Real.log_mul (by exact_mod_cast primorial_ne_zero x) (by positivity)]
    ring
  · simp

/-- Elementary partial summation. Only the wheel bound from R3 is used. -/
lemma pc_log_primorial (x : ℕ) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤
    log (primorial x : ℝ) + 0.29 * x + 0.71 * (min x 216 : ℕ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    let N := x+1
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos x
    have hstep : (N : ℝ) * (log (N+1) - log N) ≤ 1 := by
      have h := log_le_sub_one_of_pos (show (0:ℝ) < (N+1 : ℝ) / N by positivity)
      rw [log_div (by positivity) hN.ne'] at h
      rw [mul_comm, ← le_div_iff₀ hN]
      exact h.trans (by field_simp; linarith)
    have hlog : 0 ≤ log (N+1) - log N := sub_nonneg.mpr
      (log_le_log hN (by linarith))
    have hpc : (Nat.primeCounting N : ℝ) * log N - log (primorial N : ℝ) =
        (Nat.primeCounting x : ℝ) * log (x+1) - log (primorial x : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using pc_step x
    change (Nat.primeCounting N : ℝ) * log (N+1) ≤
      log (primorial N : ℝ) + 0.29 * N + 0.71 * (min N 216 : ℕ)
    have hn : (N : ℝ) = x + 1 := by simp [N]
    by_cases hx : 216 ≤ x
    · have h := H4PrimeBounds.prime_bound27' (x := N+1) (by unfold N; omega)
      have hpc' : (Nat.primeCounting N : ℝ) ≤ 0.29 * N := by
        have hN' : 217 ≤ N := by unfold N; omega
        have H : 100 * Nat.primeCounting N ≤ 29 * N := by
          rw [Nat.primeCounting_eq_primeCounting'_succ]
          omega
        have H' : (100 : ℝ) * Nat.primeCounting N ≤ 29 * N := by exact_mod_cast H
        linarith
      have hr := mul_le_mul_of_nonneg_right hpc' hlog
      rw [min_eq_right (by unfold N; omega : 216 ≤ N)]
      rw [min_eq_right hx] at ih
      linarith only [hn, ih, hpc, hr, hstep]
    · have hpc' : (Nat.primeCounting N : ℝ) ≤ N := by exact_mod_cast pi_trivial N
      have hr := mul_le_mul_of_nonneg_right hpc' hlog
      rw [min_eq_left (by unfold N; omega : N ≤ 216)]
      rw [min_eq_left (by omega : x ≤ 216)] at ih
      linarith only [hn, ih, hpc, hr, hstep]

lemma pc_linear (x : ℕ) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤ log (primorial x : ℝ) + 0.29 * x + 154 := by
  have h : ((min x 216 : ℕ) : ℝ) ≤ 216 := by exact_mod_cast min_le_right x 216
  linarith only [pc_log_primorial x, h]

lemma pc_small {x : ℕ} (hx : 400 ≤ x) :
    (Nat.primeCounting x : ℝ) * log (x+1) ≤ 2.08 * x := by
  have hprim : log (primorial x : ℝ) ≤ log ((4 : ℝ)^x) :=
    Real.log_le_log (by exact_mod_cast primorial_pos x) (by exact_mod_cast primorial_le_four_pow x)
  rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hprim
  push_cast at hprim
  have hx' : (400 : ℝ) ≤ x := by exact_mod_cast hx
  linarith only [pc_linear x, hprim, hx',
    mul_le_mul_of_nonneg_left H4Window.log2_hi' (Nat.cast_nonneg (α := ℝ) x)]

lemma base_log {I : ℝ} (hi : 16384 ≤ I) : 9.70 ≤ log I := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^14) (show (2:ℝ)^14 ≤ I by norm_num; linarith)
  rw [Real.log_pow] at h
  push_cast at h
  linarith only [h, H4Window.log2_lo']

lemma cheb_error {I : ℝ} (hi : 16384 ≤ I) : 5 * (log I + 1)^2 ≤ 0.036 * I := by
  let y := Real.sqrt I
  have hy : 128 ≤ y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hy2 : y^2 = I := Real.sq_sqrt (by linarith)
  have hy0 : 0 < y := by linarith
  have ht := H4PrimeBounds.log_le_lin y (2^7) hy0 (by norm_num)
  rw [Real.log_pow] at ht
  push_cast at ht
  have hlog : log I = 2 * log y := by
    rw [← hy2, Real.log_pow]
    norm_num
  have h₁ : log I + 1 ≤ 0.084 * y := by linarith only [hlog, ht, H4Window.log2_hi', hy]
  have h₂ : 0 ≤ log I + 1 := by linarith [base_log hi]
  have h₃ := pow_le_pow_left₀ h₂ h₁ 2
  nlinarith only [hy2, h₃, sq_nonneg y]

lemma pc_large {i : ℕ} (hi : 16384 ≤ i) :
    (Nat.primeCounting' i : ℝ) * log i ≤ 1.444 * i ∧
    (Nat.primeCounting' i : ℝ) ≤ 0.15 * i := by
  have hI : (16384 : ℝ) ≤ i := by exact_mod_cast hi
  have hle : (Nat.primeCounting' i : ℝ) * log i ≤
      (Nat.primeCounting i : ℝ) * log (i+1) := by
    have hpc : Nat.primeCounting' i ≤ Nat.primeCounting i :=
      Nat.monotone_primeCounting' (Nat.le_succ _)
    apply mul_le_mul (by exact_mod_cast hpc) (log_le_log (by linarith) (by linarith))
      (log_nonneg (by linarith)) (by positivity)
  have h : (Nat.primeCounting' i : ℝ) * log i ≤ 1.444 * i := by
    linarith only [hle, H4Window.log_primorial_le i, pc_linear i, cheb_error hI, hI]
  exact ⟨h, by linarith only [h, hI,
    mul_le_mul_of_nonneg_left (base_log hI) (Nat.cast_nonneg (Nat.primeCounting' i))]⟩

/-- Chord bound for the logarithm on [1/40,1/2]. -/
lemma log_chord {x : ℝ} (hl : 1/40 ≤ x) (hu : x ≤ 1/2) :
    1.9 + 12.5*x ≤ 9.7 + 2*log x := by
  let a := (1/2 - x) * (40/19)
  let b := (x - 1/40) * (40/19)
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hab : a+b = 1 := by unfold a b; ring
  have hx : a * (1/40) + b * (1/2) = x := by unfold a b; ring
  have h₁ : (-3.69 : ℝ) ≤ log (1/40) := by
    rw [show (1/40 : ℝ) = (2^3*5)⁻¹ by norm_num, Real.log_inv,
      log_mul (by norm_num) (by norm_num), log_pow]
    push_cast
    linarith only [H4Window.log2_hi', H4Window.log5_hi]
  have h₂ : (-0.694 : ℝ) ≤ log (1/2) := by
    rw [one_div, log_inv]
    linarith only [H4Window.log2_hi']
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1/40 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1/2 : ℝ) ∈ Set.Ioi 0 by norm_num) ha hb hab
  simp only [smul_eq_mul, hx] at h
  linarith only [h, ha, hb, hab, hx, mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hb]

lemma root_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) (hlo : n ≤ 4096*i) :
    1.9 * (i:ℝ) + 12.5 * (Nat.sqrt n : ℝ) ≤ (i:ℝ) * (log n - log i) := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hN : (10:ℝ)*i ≤ n := by exact_mod_cast hn
  have hI0 : (0:ℝ) < i := by linarith
  have hN0 : (0:ℝ) < n := by linarith
  have hu : (2:ℝ) * Nat.sqrt n ≤ i := by
    have hsq : (2 * Nat.sqrt n)^2 ≤ i^2 := by
      nlinarith [Nat.sqrt_le' n, Nat.mul_le_mul_right i hi]
    exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsq
  by_cases hx : (Nat.sqrt n : ℝ) / i < 1/40
  · have h := log_le_log (by positivity) hN
    rw [log_mul (by norm_num) hI0.ne'] at h
    have hle : (2.3:ℝ) ≤ log n - log i := by linarith only [h, H4PrimeBounds.log10_ge]
    rw [div_lt_iff₀ hI0] at hx
    linarith only [hx, hI, mul_le_mul_of_nonneg_left hle hI0.le]
  have h := log_chord (le_of_not_gt hx) ((div_le_iff₀ hI0).mpr (by linarith))
  have ht : (0:ℝ) < Nat.sqrt n := by
    have ht' : 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
    exact_mod_cast ht'
  rw [log_div ht.ne' hI0.ne'] at h
  have hs := log_le_log (by positivity : 0 < (Nat.sqrt n : ℝ)^2)
    (show (Nat.sqrt n : ℝ)^2 ≤ n by exact_mod_cast Nat.sqrt_le' n)
  rw [log_pow] at hs
  push_cast at hs
  have hc : 1.9 + 12.5 * ((Nat.sqrt n : ℝ) / i) ≤ log n - log i := by
    linarith only [h, hs, base_log hI]
  have hf := mul_le_mul_of_nonneg_left hc hI0.le
  have hid : (i:ℝ) * (1.9 + 12.5 * ((Nat.sqrt n : ℝ) / i)) =
      1.9 * (i:ℝ) + 12.5 * (Nat.sqrt n : ℝ) := by field_simp
  rw [hid] at hf
  exact hf

lemma count_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 10*i ≤ n) :
    (Nat.primeCounting' (Nat.sqrt n + 1) : ℝ) * log n ≤ 4.16 * (Nat.sqrt n : ℝ) := by
  have ht : 400 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hN : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : n < (Nat.sqrt n+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hle : (n:ℝ) ≤ ((Nat.sqrt n : ℝ)+1)^2 := by exact_mod_cast hs.le
  have h := log_le_log hN hle
  rw [log_pow] at h
  push_cast at h
  rw [← Nat.primeCounting_eq_primeCounting'_succ]
  linarith only [pc_small ht, mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting (Nat.sqrt n)))]

lemma low_cost {s i : ℕ} (hi : 16384 ≤ i) (hsi : 3*s ≤ i+1) :
    2/3 * log (primorial (2*s) : ℝ) ≤ 0.52 * i := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hs : (3:ℝ)*s ≤ i+1 := by exact_mod_cast hsi
  have hc := H4Window.log_primorial_le (2*s)
  have hlog : (log (2*s : ℕ) + 1)^2 ≤ (log i + 1)^2 := by
    apply pow_le_pow_left₀
    · have hu := H4Window.log_nat_mono (show 0 ≤ 2*s by omega)
      rw [Nat.cast_zero, Real.log_zero] at hu
      linarith
    · exact add_le_add_left (H4Window.log_nat_mono (show 2*s ≤ i by omega)) _
  push_cast at hc hlog
  linarith only [hc, cheb_error hI, hlog, hI, hs]

lemma far_cost {n i : ℕ} (hi : 16384 ≤ i) (hn : 4096*i ≤ n) :
    (Nat.primeCounting' i : ℝ) * log n ≤ (i:ℝ) * (0.333 * (log n - log i) - 0.075) := by
  have hI : (16384:ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0:ℝ) < i := by linarith
  have hN : (2:ℝ)^12*i ≤ n := by norm_num; exact_mod_cast hn
  have h := log_le_log (by positivity) hN
  rw [log_mul (by norm_num) hI0.ne', Real.log_pow] at h
  push_cast at h
  have hl : 8.31 ≤ log n - log i := by linarith only [h, H4Window.log2_lo']
  obtain ⟨hpc,hpc'⟩ := pc_large hi
  linarith only [hpc, mul_le_mul_of_nonneg_left hl hI0.le,
    mul_le_mul_of_nonneg_right hpc' (show 0 ≤ log n - log i by linarith), hI]

/-- No restriction on the larger column is needed above index 16383. -/
theorem large_indices (n i : ℕ) (hi : 16384 ≤ i) (hni : 2*i+2 ≤ n) :
    Certificate n i := by
  by_cases hn : n ≤ 10*i
  · obtain ⟨p,hp,hlo,hhi⟩ := H4Window.nagura10
      (by simpa only [div_one] using H4Window.LB_L1)
      (by simpa only [div_one] using H4Window.UB_U1) (n-i) (by omega)
    exact Or.inl ⟨p, hp, by omega, by omega⟩
  by_contra hbad
  let s := (i+1)/3
  have hsi : 3*s ≤ i+1 := by unfold s; omega
  have his : i ≤ 3*s+1 := by unfold s; omega
  have h := grid_comparison hi (by omega) his hsi hni hbad
  by_cases hn' : n ≤ 4096*i
  · have hu := near_cost (by omega : 0 < n) (by omega : 2*s < i)
    have h₁ := root_cost hi (by omega) hn'
    have h₂ := count_cost hi (by omega : 10*i ≤ n)
    have h₃ := low_cost hi hsi
    linarith only [h.trans_le hu, h₁, h₂, h₃, Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]
  · have hl := H4Window.log_nat_mono (cap_at_i (i := i) (by omega : 0 < n))
    rw [Nat.cast_pow, log_pow] at hl
    have hq := log_nonneg (Nat.one_le_cast.mpr (weight_positive s i) :
      (1:ℝ) ≤ ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*s then 1 else 3) : ℕ) : ℝ))
    linarith only [hl, hq, h, far_cost hi (by omega : 4096*i ≤ n)]

lemma medium_bound {i a b R C : ℕ} (hi : 0 < i) (hR : 0 < R)
    (ha : a ≤ i) (hb : i ≤ b)
    {P : List ℕ} (hnd : P.Nodup) (hp : ∀ p : ℕ, p.Prime → p < i → p ∈ P)
    (hpos : ∀ p ∈ P, 1 ≤ p ∧ p < b)
    (h : (R*b)^(3*P.length) ≤ 2^(C*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod) :
    (R*i)^(3*Nat.primeCounting' i) ≤ 2^(C*i/5) *
      ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3) := by
  let S := (range i).filter Nat.Prime
  let T := P.toFinset
  let w (k p : ℕ) := p ^ (if p ≤ 2*((k+1)/3) then 1 else 3)
  have hS : S ⊆ T := by
    intro p h
    exact List.mem_toFinset.mpr (hp p (mem_filter.mp h).2 (mem_range.mp (mem_filter.mp h).1))
  have hpc : Nat.primeCounting' i = S.card := Nat.count_eq_card_filter_range _ _
  have hT : P.length = T.card := (List.toFinset_card_of_nodup hnd).symm
  have hlen : P.length = S.card + (T \ S).card := by
    rw [hT, card_sdiff_of_subset hS, Nat.add_sub_of_le (card_le_card hS)]
  have hs : (∏ p ∈ S, w b p) ≤ ∏ p ∈ S, w i p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    apply Nat.pow_le_pow_right (mem_filter.mp h).2.pos
    split_ifs <;> omega
  have ht : (∏ p ∈ T \ S, w b p) ≤ (R*b)^(3*(T \ S).card) := by
    rw [pow_mul, ← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    have hp' := hpos p (List.mem_toFinset.mp (mem_sdiff.mp h).1)
    have hbr : b ≤ R*b := Nat.le_mul_of_pos_left _ hR
    exact (Nat.pow_le_pow_right hp'.1 (show (if p ≤ 2*((b+1)/3) then 1 else 3) ≤ 3 by
      split <;> decide)).trans (Nat.pow_le_pow_left (by omega) _)
  rw [hpc]
  have hbp : 0 < b := by omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (R*b)^(3*(T \ S).card))
  calc
    _ ≤ (R*b)^(3*S.card) * (R*b)^(3*(T \ S).card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left R hb) _)
    _ = (R*b)^(3*P.length) := by rw [hlen, Nat.mul_add, pow_add]
    _ ≤ _ := h.trans (by
      rw [← List.prod_toFinset _ hnd, ← prod_sdiff hS, Nat.mul_comm (Finset.prod (T \ S) (w b)),
        Nat.mul_assoc (2 ^ (C*i/5))]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ ha))) (Nat.mul_le_mul hs ht))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
lemma medium_start (i : ℕ) (h1 : 240 ≤ i) (h2 : i ≤ 599) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ P : List ℕ, P.Nodup ∧
      (∀ p : ℕ, p.Prime → p < i → p ∈ P) ∧ (∀ p ∈ P, 1 ≤ p ∧ p < b) ∧
      (512*b)^(3*P.length) ≤ 2^(44*a/5) *
        (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod := by
  let data : List (ℕ × ℕ) := [(240, 241), (242, 244), (245, 250), (251, 257), (258, 268), (269, 277), (278, 283), (284, 293), (294, 311), (312, 334), (335, 359), (360, 389), (390, 424), (425, 467), (468, 523), (524, 599)]
  let sieve := (List.range 599).filter (fun p => decide (2 ≤ p ∧
    p.gcd (min 127 (p-1)).factorial = 1))
  let good (r : ℕ × ℕ) : Bool :=
    let a := r.1
    let b := r.2
    let P := sieve.filter (fun p => decide (p < b))
    decide ((512*b)^(3*P.length) ≤ 2^(44*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod)
  have h : data.all good = true := by
    unfold data good sieve
    decide +kernel
  have hu : ∃ r ∈ data, r.1 ≤ i ∧ i ≤ r.2 := by
    simp only [data, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    omega
  obtain ⟨⟨a,b⟩,hab,ha,hb⟩ := hu
  refine ⟨a,b,ha,hb,sieve.filter (fun p => decide (p < b)),
    (List.nodup_range.filter _).filter _, ?_, ?_, of_decide_eq_true (List.all_eq_true.mp h (a,b) hab)⟩
  · intro p hp hpi
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, decide_eq_true (by omega)⟩
    apply decide_eq_true
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_right _ _) (by have := hp.two_le; omega))⟩
  · intro p h
    simp only [sieve, List.mem_filter, decide_eq_true_eq] at h
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
lemma medium_end (i : ℕ) (h1 : 600 ≤ i) (h2 : i ≤ 16383) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ P : List ℕ, P.Nodup ∧
      (∀ p : ℕ, p.Prime → p < i → p ∈ P) ∧ (∀ p ∈ P, 1 ≤ p ∧ p < b) ∧
      (128*b)^(3*P.length) ≤ 2^(34*a/5) *
        (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod := by
  let data : List (ℕ × ℕ) := [(600, 619), (620, 646), (647, 673), (674, 700), (701, 736), (737, 781), (782, 839), (840, 907), (908, 988), (989, 1087), (1088, 1213), (1214, 1367), (1368, 1558), (1559, 1650), (1651, 1798), (1799, 2121), (2122, 2539), (2540, 3083), (3084, 3821), (3822, 4831), (4832, 6221), (6222, 8215), (8216, 11083), (11084, 15265), (15266, 16383)]
  let sieve := (List.range 16383).filter (fun p => decide (2 ≤ p ∧
    p.gcd (min 127 (p-1)).factorial = 1))
  let good (r : ℕ × ℕ) : Bool :=
    let a := r.1
    let b := r.2
    let P := sieve.filter (fun p => decide (p < b))
    decide ((128*b)^(3*P.length) ≤ 2^(34*a/5) *
      (P.map (fun p => p ^ (if p ≤ 2*((b+1)/3) then 1 else 3))).prod)
  have h : data.all good = true := by
    unfold data good sieve
    decide +kernel
  have hu : ∃ r ∈ data, r.1 ≤ i ∧ i ≤ r.2 := by
    simp only [data, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false]
    omega
  obtain ⟨⟨a,b⟩,hab,ha,hb⟩ := hu
  refine ⟨a,b,ha,hb,sieve.filter (fun p => decide (p < b)),
    (List.nodup_range.filter _).filter _, ?_, ?_, of_decide_eq_true (List.all_eq_true.mp h (a,b) hab)⟩
  · intro p hp hpi
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, decide_eq_true (by omega)⟩
    apply decide_eq_true
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (lt_of_le_of_lt (min_le_right _ _) (by have := hp.two_le; omega))⟩
  · intro p h
    simp only [sieve, List.mem_filter, decide_eq_true_eq] at h
    omega

lemma medium_cost {n i k : ℕ} (hi : 240 ≤ i) (hk : k = 7 ∨ k = 9) (hn : 2^k*i ≤ n)
    (hb : (2^k*i)^(3*Nat.primeCounting' i) ≤ 2^((5*k-1)*i/5) *
      ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3)) :
    log ((∏ p ∈ (range i).filter Nat.Prime, p ^ Nat.log p n : ℕ) : ℝ) -
      log ((∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3) : ℕ) : ℝ) / 3 ≤
    (i:ℝ) * (0.3263 * (log n - log i) + 0.0004) := by
  let Q := ∏ p ∈ (range i).filter Nat.Prime, p ^ (if p ≤ 2*((i+1)/3) then 1 else 3)
  let c := Nat.primeCounting' i
  let T := (5*k-1)*i/5
  have hQ : 0 < Q := weight_positive _ _
  have hi0 : 0 < i := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hpc : (c:ℝ) ≤ 0.3263 * i := by
    have hpc : 7 * c ≤ 2 * i := H4PrimeBounds.prime_bound27' (by omega)
    have hpc' : (7:ℝ) * c ≤ 2 * i := by exact_mod_cast hpc
    linarith only [hpc', Nat.cast_nonneg (α := ℝ) i]
  have hlog : (2:ℝ)^k * i ≤ n := by exact_mod_cast hn
  have h := log_le_log (by positivity) hlog
  rw [log_mul (by positivity) (by positivity), log_pow] at h
  have hcost : (0:ℝ) ≤ log n - (k * log 2 + log i) := sub_nonneg.mpr h
  have h₁ := mul_le_mul_of_nonneg_right hpc hcost
  have hb' : ((2:ℝ)^k*i)^(3*c) ≤ 2^T * (Q:ℝ) := by exact_mod_cast hb
  have h₂ := log_le_log (by positivity) hb'
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity)
    (by positivity), log_pow] at h₂
  push_cast at h₂
  have hT : 10000*T ≤ 9789*k*i := by
    unfold T
    rcases hk with rfl | rfl <;> omega
  have hT' : (10000:ℝ) * T ≤ 9789*k*i := by exact_mod_cast hT
  have h₃ := mul_le_mul_of_nonneg_right hT' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₄ := H4Window.log_nat_mono (cap_at_i (i := i) hn0)
  rw [Nat.cast_pow, log_pow] at h₄
  change _ ≤ (c:ℝ) * log n at h₄
  linarith only [h₁, h₂, h₃, h₄, Nat.cast_nonneg (α := ℝ) i]

lemma medium_indices (n i : ℕ) (hi : 240 ≤ i) (hu : i ≤ 16383)
    (hni : 2*i+2 ≤ n)
    (hrows : (i < 600 → 512*i ≤ n) ∧ (600 ≤ i → 128*i ≤ n)) :
    Certificate n i := by
  by_contra hbad
  have h := medium_comparison (s := (i+1)/3) hi (by omega : 128*i ≤ n) (by omega) (by omega)
    hni hbad
  by_cases h600 : i < 600
  · obtain ⟨a,b,ha,hb,P,hnd,hp,hpos,hB⟩ := medium_start i hi (by omega)
    have he := medium_bound (by omega : 0 < i) (by norm_num : 0 < 512) ha hb hnd hp hpos
      (C := 44) hB
    exact (not_lt_of_ge (medium_cost (k := 9) hi (by decide) (hrows.1 h600) he)) h
  · obtain ⟨a,b,ha,hb,P,hnd,hp,hpos,hB⟩ := medium_end i (by omega) hu
    have he := medium_bound (by omega : 0 < i) (by norm_num : 0 < 128) ha hb hnd hp hpos
      (C := 34) hB
    exact (not_lt_of_ge (medium_cost (k := 7) hi (by decide) (hrows.2 (by omega)) he)) h

/-- A finite chain of primes. Consecutive entries can be separated either
by a prescribed absolute bound, or by a relative bound. -/
lemma chain_window (d R T : ℕ) (n i : ℕ) (hi : d ≤ i) (hr : R = 0 ∨ n ≤ R*i)
    (xs : List ℕ) (a : ℕ) (ha : a ≤ n) (hn : n < xs.getLastD a)
    (hs : (a :: xs).all (fun p =>
      decide (2 ≤ p ∧ p < T^2 ∧ p.gcd (min (T-1) (p-1)).factorial = 1)) = true)
    (hg : ((a :: xs).zip xs).all (fun t => decide
      (t.2 ≤ t.1+d ∨ (R-1)*(t.2-1) < R*t.1)) = true) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  induction xs generalizing a with
  | nil =>
    change n < a at hn
    omega
  | cons b xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hs
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hg
    rw [List.getLastD_cons] at hn
    by_cases hb : b ≤ n
    · exact ih b hb hn hs.2 hg.2
    have hap : a.Prime := by
      have hh := of_decide_eq_true hs.1
      by_contra h
      let q := a.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hq' : q < a := (Nat.not_prime_iff_minFac_lt hh.1).mp h
      have hqT : q < T :=
        lt_of_le_of_lt (Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hq.pos).mp
          (Nat.minFac_le_div (by omega) h))) (Nat.sqrt_lt'.mpr hh.2.1)
      have hd : q ∣ a.gcd (min (T-1) (a-1)).factorial :=
        Nat.dvd_gcd (Nat.minFac_dvd a) (Nat.dvd_factorial hq.pos (by omega))
      rw [hh.2.2] at hd
      exact hq.ne_one (Nat.eq_one_of_dvd_one hd)
    refine ⟨a, hap, ha, ?_⟩
    have hgap : b ≤ a+d ∨ (R-1)*(b-1) < R*a := hg.1
    rcases hgap with hg | hg
    · omega
    by_contra! h
    rcases hr with rfl | hr
    · simp at hg
    have hl := Nat.mul_le_mul_left R h
    have hu := Nat.mul_le_mul_left (R-1) (show n ≤ b-1 by omega)
    rw [Nat.mul_add] at hl
    rw [Nat.sub_mul, Nat.one_mul] at hu
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_short (n i : ℕ) (hi : 35 ≤ i) (ha : 2 ≤ n) (hb : n < 8209) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    37, 71, 103, 137, 167, 199, 233, 263, 293, 317, 349, 383,
    409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743,
    773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103,
    1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439,
    1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789,
    1823, 1847, 1879, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131,
    2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371, 2399, 2423, 2447,
    2477, 2503, 2531, 2557, 2591, 2621, 2647, 2677, 2711, 2741, 2767, 2801,
    2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3083, 3109, 3137,
    3169, 3203, 3229, 3259, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3467,
    3499, 3533, 3559, 3593, 3623, 3643, 3677, 3709, 3739, 3769, 3803, 3833,
    3863, 3889, 3923, 3947, 3967, 4001, 4027, 4057, 4091, 4111, 4139, 4159,
    4177, 4211, 4243, 4273, 4297, 4327, 4357, 4391, 4423, 4457, 4483, 4517,
    4549, 4583, 4603, 4637, 4663, 4691, 4723, 4751, 4783, 4817, 4831, 4861,
    4889, 4919, 4951, 4973, 5003, 5023, 5051, 5081, 5113, 5147, 5179, 5209,
    5237, 5261, 5281, 5309, 5333, 5351, 5381, 5413, 5443, 5477, 5507, 5531,
    5563, 5591, 5623, 5657, 5689, 5717, 5749, 5783, 5813, 5843, 5869, 5903,
    5927, 5953, 5987, 6011, 6043, 6073, 6101, 6133, 6163, 6197, 6229, 6263,
    6287, 6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521, 6553, 6581,
    6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6827, 6857, 6883, 6917,
    6949, 6983, 7013, 7043, 7069, 7103, 7129, 7159, 7193, 7219, 7253, 7283,
    7309, 7333, 7351, 7369, 7393, 7417, 7451, 7481, 7507, 7541, 7573, 7607,
    7639, 7673, 7703, 7727, 7759, 7793, 7823, 7853, 7883, 7907, 7937, 7963,
    7993, 8017, 8039, 8069, 8101, 8123, 8147, 8179, 8209]
  refine chain_window 35 0 91 n i hi (by omega) xs 2 ha ?_ ?_ ?_
  · have ht : xs.getLastD 2 = 8209 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_1 (n i : ℕ) (hi : 240 ≤ i) (ha : 8191 ≤ n) (hb : n < 81799)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    8431, 8669, 8893, 9133, 9371, 9601, 9839, 10079, 10313, 10531, 10771, 11003,
    11243, 11483, 11719, 11959, 12197, 12437, 12671, 12911, 13151, 13381, 13619, 13859,
    14087, 14327, 14563, 14797, 15031, 15271, 15511, 15749, 15973, 16193, 16433, 16673,
    16903, 17137, 17377, 17609, 17839, 18077, 18313, 18553, 18793, 19031, 19267, 19507,
    19739, 19979, 20219, 20443, 20681, 20921, 21157, 21397, 21617, 21851, 22091, 22307,
    22543, 22783, 23021, 23251, 23473, 23689, 23929, 24169, 24407, 24631, 24859, 25097,
    25321, 25561, 25801, 26041, 26267, 26501, 26737, 26959, 27197, 27437, 27673, 27901,
    28123, 28351, 28591, 28817, 29033, 29269, 29501, 29741, 29959, 30197, 30431, 30671,
    30911, 31151, 31391, 31627, 31859, 32099, 32327, 32563, 32803, 33037, 33247, 33487,
    33721, 33961, 34183, 34421, 34651, 34883, 35117, 35353, 35593, 35831, 36067, 36307,
    36541, 36781, 37021, 37253, 37493, 37717, 37957, 38197, 38431, 38671, 38903, 39139,
    39373, 39607, 39847, 40087, 40289, 40529, 40763, 40993, 41233, 41467, 41687, 41927,
    42157, 42397, 42611, 42841, 43067, 43291, 43517, 43753, 43991, 44221, 44453, 44687,
    44927, 45161, 45389, 45613, 45853, 46093, 46327, 46567, 46807, 47041, 47279, 47513,
    47743, 47981, 48221, 48449, 48679, 48907, 49139, 49369, 49603, 49843, 50077, 50311,
    50551, 50789, 51001, 51241, 51481, 51721, 51949, 52189, 52391, 52631, 52861, 53101,
    53327, 53551, 53791, 54013, 54251, 54469, 54709, 54949, 55171, 55411, 55639, 55871,
    56101, 56333, 56569, 56809, 57047, 57287, 57527, 57751, 57991, 58231, 58453, 58693,
    58921, 59159, 59399, 59629, 59863, 60103, 60343, 60539, 60779, 61007, 61231, 61471,
    61703, 61933, 62171, 62401, 62639, 62873, 63113, 63353, 63589, 63823, 64063, 64303,
    64513, 64747, 64969, 65203, 65437, 65677, 65899, 66137, 66377, 66617, 66853, 67079,
    67307, 67547, 67783, 68023, 68261, 68501, 68737, 68963, 69203, 69439, 69677, 69911,
    70141, 70381, 70621, 70853, 71089, 71329, 71569, 71809, 72047, 72287, 72503, 72739,
    72977, 73189, 73421, 73651, 73883, 74101, 74323, 74561, 74797, 75037, 75277, 75511,
    75743, 75983, 76213, 76441, 76679, 76919, 77153, 77383, 77621, 77849, 78079, 78317,
    78553, 78791, 79031, 79259, 79493, 79699, 79939, 80177, 80407, 80629, 80863, 81101,
    81331, 81569, 81799]
  refine chain_window 240 512 287 n i hi (by omega) xs 8191 ha ?_ ?_ ?_
  · have ht : xs.getLastD 8191 = 81799 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_2 (n i : ℕ) (hi : 240 ≤ i) (ha : 81799 ≤ n) (hb : n < 159541)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    82039, 82279, 82507, 82729, 82963, 83203, 83443, 83663, 83903, 84143, 84377, 84589,
    84827, 85061, 85297, 85531, 85751, 85991, 86209, 86441, 86677, 86869, 87107, 87337,
    87559, 87797, 88037, 88261, 88499, 88729, 88969, 89209, 89449, 89689, 89923, 90163,
    90403, 90641, 90863, 91099, 91331, 91571, 91811, 92051, 92269, 92507, 92737, 92959,
    93199, 93427, 93637, 93871, 94111, 94351, 94583, 94823, 95063, 95287, 95527, 95747,
    95987, 96223, 96461, 96697, 96931, 97171, 97397, 97613, 97849, 98081, 98321, 98561,
    98801, 99041, 99277, 99497, 99733, 99971, 100207, 100447, 100673, 100913, 101149, 101383,
    101611, 101839, 102079, 102317, 102551, 102769, 103007, 103237, 103471, 103703, 103919, 104149,
    104383, 104623, 104851, 105071, 105277, 105517, 105751, 105983, 106219, 106453, 106693, 106921,
    107137, 107377, 107609, 107843, 108079, 108301, 108541, 108769, 109001, 109229, 109469, 109673,
    109913, 110129, 110359, 110597, 110821, 111053, 111271, 111509, 111733, 111973, 112213, 112429,
    112663, 112901, 113131, 113371, 113591, 113819, 114043, 114281, 114493, 114713, 114941, 115163,
    115399, 115637, 115877, 116113, 116351, 116579, 116819, 117053, 117281, 117517, 117757, 117991,
    118219, 118457, 118691, 118931, 119159, 119389, 119627, 119851, 120091, 120331, 120569, 120779,
    121019, 121259, 121493, 121727, 121967, 122207, 122443, 122663, 122891, 123127, 123341, 123583,
    123821, 124021, 124249, 124493, 124721, 124951, 125183, 125423, 125669, 125899, 126143, 126359,
    126601, 126839, 127081, 127321, 127549, 127781, 128021, 128257, 128489, 128717, 128969, 129221,
    129469, 129719, 129971, 130223, 130477, 130729, 130981, 131231, 131479, 131731, 131969, 132199,
    132439, 132697, 132953, 133213, 133451, 133711, 133967, 134227, 134489, 134753, 135017, 135281,
    135533, 135799, 136057, 136319, 136573, 136841, 137089, 137353, 137597, 137867, 138113, 138373,
    138641, 138899, 139169, 139439, 139709, 139981, 140249, 140521, 140779, 141041, 141311, 141587,
    141863, 142123, 142391, 142657, 142907, 143177, 143443, 143719, 143999, 144271, 144541, 144817,
    145091, 145361, 145643, 145903, 146173, 146449, 146719, 146989, 147263, 147551, 147827, 148091,
    148381, 148669, 148957, 149249, 149533, 149803, 150097, 150383, 150659, 150929, 151213, 151507,
    151799, 152093, 152389, 152681, 152959, 153259, 153557, 153841, 154127, 154423, 154723, 155017,
    155317, 155621, 155921, 156227, 156521, 156823, 157127, 157433, 157739, 158047, 158357, 158663,
    158959, 159233, 159541]
  refine chain_window 240 512 400 n i hi (by omega) xs 81799 ha ?_ ?_ ?_
  · have ht : xs.getLastD 81799 = 159541 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_3 (n i : ℕ) (hi : 240 ≤ i) (ha : 159541 ≤ n) (hb : n < 291443)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    159853, 160163, 160453, 160757, 161071, 161387, 161683, 161999, 162293, 162611, 162917, 163223,
    163543, 163861, 164173, 164477, 164789, 165103, 165397, 165721, 166043, 166363, 166679, 166987,
    167311, 167633, 167953, 168281, 168601, 168913, 169243, 169567, 169891, 170213, 170539, 170873,
    171203, 171539, 171869, 172199, 172519, 172853, 173191, 173501, 173839, 174169, 174491, 174829,
    175141, 175481, 175811, 176153, 176497, 176819, 177131, 177473, 177811, 178151, 178489, 178831,
    179173, 179519, 179849, 180181, 180533, 180883, 181219, 181553, 181903, 182243, 182599, 182957,
    183307, 183661, 184013, 184369, 184727, 185089, 185441, 185797, 186161, 186481, 186841, 187193,
    187559, 187927, 188291, 188653, 189019, 189389, 189757, 190129, 190471, 190843, 191189, 191563,
    191929, 192271, 192637, 193013, 193387, 193763, 194141, 194521, 194899, 195281, 195659, 196039,
    196387, 196771, 197147, 197521, 197893, 198281, 198659, 199039, 199429, 199819, 200201, 200591,
    200983, 201359, 201743, 202129, 202519, 202907, 203293, 203669, 204067, 204461, 204859, 205253,
    205651, 206051, 206447, 206827, 207227, 207629, 208009, 208409, 208807, 209213, 209623, 210031,
    210437, 210839, 211247, 211661, 212057, 212467, 212881, 213289, 213659, 214069, 214483, 214891,
    215309, 215723, 216133, 216553, 216973, 217397, 217823, 218249, 218677, 219103, 219529, 219959,
    220373, 220793, 221219, 221623, 222043, 222461, 222883, 223319, 223757, 224177, 224611, 225037,
    225461, 225889, 226313, 226753, 227191, 227629, 228061, 228479, 228923, 229351, 229799, 230239,
    230683, 231131, 231571, 232013, 232459, 232907, 233357, 233777, 234217, 234673, 235117, 235577,
    236021, 236479, 236917, 237379, 237821, 238267, 238729, 239179, 239641, 240109, 240571, 241037,
    241489, 241951, 242419, 242887, 243343, 243809, 244261, 244733, 245209, 245683, 246151, 246613,
    247087, 247553, 248033, 248509, 248987, 249463, 249947, 250433, 250919, 251393, 251879, 252359,
    252829, 253321, 253811, 254299, 254791, 255259, 255757, 256219, 256721, 257221, 257717, 258211,
    258707, 259213, 259717, 260213, 260723, 261229, 261739, 262237, 262747, 263257, 263761, 264269,
    264787, 265277, 265787, 266297, 266801, 267317, 267833, 268343, 268861, 269387, 269897, 270421,
    270937, 271463, 271981, 272507, 273029, 273551, 274081, 274609, 275147, 275677, 276209, 276739,
    277279, 277813, 278353, 278891, 279431, 279977, 280513, 281053, 281581, 282127, 282679, 283211,
    283763, 284311, 284857, 285377, 285871, 286427, 286987, 287549, 288109, 288661, 289213, 289771,
    290327, 290879, 291443]
  refine chain_window 240 512 540 n i hi (by omega) xs 159541 ha ?_ ?_ ?_
  · have ht : xs.getLastD 159541 = 291443 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_4 (n i : ℕ) (hi : 240 ≤ i) (ha : 291443 ≤ n) (hb : n < 307033)
    (hr : n ≤ 512*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    291997, 292561, 293129, 293701, 294269, 294829, 295387, 295961, 296519, 297097, 297659, 298237,
    298819, 299401, 299983, 300569, 301153, 301711, 302299, 302891, 303473, 304067, 304663, 305243,
    305839, 306437, 307033]
  refine chain_window 240 512 555 n i hi (by omega) xs 291443 ha ?_ ?_ ?_
  · have ht : xs.getLastD 291443 = 307033 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_5 (n i : ℕ) (hi : 600 ≤ i) (ha : 306437 ≤ n) (hb : n < 952921)
    (hr : n ≤ 128*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    308849, 311279, 313727, 316193, 318683, 321193, 323717, 326257, 328813, 331399, 333997, 336613,
    339263, 341927, 344611, 347317, 350039, 352771, 355549, 358349, 361159, 363989, 366853, 369739,
    372637, 375569, 378523, 381487, 384487, 387509, 390553, 393629, 396719, 399793, 402923, 406093,
    409291, 412493, 415729, 418997, 422291, 425609, 428957, 432323, 435709, 439133, 442579, 446053,
    449563, 453073, 456641, 460231, 463849, 467497, 471179, 474857, 478589, 482351, 486139, 489961,
    493817, 497701, 501617, 505559, 509521, 513533, 517577, 521641, 525739, 529871, 534043, 538249,
    542483, 546739, 551039, 555361, 559709, 564103, 568541, 573007, 577517, 582037, 586609, 591193,
    595843, 600529, 605257, 609997, 614773, 619613, 624487, 629401, 634343, 639337, 644363, 649427,
    654541, 659693, 664879, 670099, 675347, 680657, 686011, 691409, 696853, 702341, 707869, 713417,
    719027, 724651, 730339, 736063, 741859, 747679, 753547, 759467, 765439, 771461, 777479, 783599,
    789749, 795947, 802189, 808481, 814841, 821209, 827639, 834151, 840713, 847321, 853981, 860701,
    867467, 874277, 881159, 888091, 895079, 902119, 909217, 916367, 923581, 930847, 938129, 945481,
    952921]
  refine chain_window 600 128 977 n i hi (by omega) xs 306437 ha ?_ ?_ ?_
  · have ht : xs.getLastD 306437 = 952921 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
lemma supply_6 (n i : ℕ) (hi : 600 ≤ i) (ha : 952921 ≤ n) (hb : n < 2102533)
    (hr : n ≤ 128*i) :
    ∃ p, p.Prime ∧ p ≤ n ∧ n < p+i := by
  let xs : List ℕ := [
    960419, 967979, 975599, 983267, 991009, 998813, 1006651, 1014571, 1022531, 1030583, 1038691, 1046867,
    1055083, 1063379, 1071743, 1080173, 1088671, 1097237, 1105873, 1114577, 1123351, 1132177, 1141087, 1150063,
    1159091, 1168187, 1177331, 1186597, 1195937, 1205339, 1214827, 1224389, 1234003, 1243717, 1253479, 1263347,
    1273291, 1283297, 1293401, 1303573, 1313827, 1324171, 1334569, 1345051, 1355623, 1366297, 1377043, 1387879,
    1398781, 1409791, 1420891, 1432073, 1443341, 1454701, 1466147, 1477661, 1489297, 1501021, 1512829, 1524707,
    1536683, 1548779, 1560973, 1573237, 1585603, 1598089, 1610659, 1623319, 1636091, 1648963, 1661939, 1675013,
    1688201, 1701493, 1714891, 1728361, 1741969, 1755653, 1769473, 1783391, 1797413, 1811561, 1825819, 1840183,
    1854673, 1869271, 1883989, 1898807, 1913749, 1928813, 1943993, 1959283, 1974701, 1990249, 2005919, 2021711,
    2037619, 2053661, 2069827, 2086111, 2102533]
  refine chain_window 600 128 1451 n i hi (by omega) xs 952921 ha ?_ ?_ ?_
  · have ht : xs.getLastD 952921 = 2102533 := by unfold xs; decide +kernel
    rwa [ht]
  · unfold xs
    decide +kernel
  · unfold xs
    decide +kernel


/-- Assemble the prime-window and strict product alternatives. -/
theorem all_rows (n i : ℕ) (hi : 35 ≤ i) (hni : 2*i+2 ≤ n) :
    Certificate n i := by
  have win : (∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p+i) → Certificate n i := Or.inl
  by_cases hbig : 16384 ≤ i
  · exact large_indices n i hbig hni
  by_cases hn : n < 8192
  · exact win (supply_short n i hi (by omega) (by omega))
  by_cases hs : i < 240
  · exact low_conclusion n i hi (by omega) (by omega) hni
  by_cases hfar : (i < 600 → 512*i ≤ n) ∧ (600 ≤ i → 128*i ≤ n)
  · exact medium_indices n i (by omega) (by omega) hni hfar
  apply win
  by_cases h1 : n < 81799
  · exact supply_1 n i (by omega) (by omega) h1 (by omega)
  by_cases h2 : n < 159541
  · exact supply_2 n i (by omega) (by omega) h2 (by omega)
  by_cases h3 : n < 291443
  · exact supply_3 n i (by omega) (by omega) h3 (by omega)
  by_cases h4 : n < 307033
  · exact supply_4 n i (by omega) (by omega) h4 (by omega)
  by_cases h5 : n < 952921
  · exact supply_5 n i (by omega) (by omega) h5 (by omega)
  exact supply_6 n i (by omega) (by omega) (by omega) (by omega)

end H4Bounds

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R2_H3_R2.H4 := by
  intro n i hi hni
  exact H4Bounds.all_rows n i hi hni
