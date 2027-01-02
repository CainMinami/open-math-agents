import OMAReductions.R_Erdos308_erdos_308_variants_croot_R1_H2_R1
import Mathlib

/-! The first Mertens estimate follows the log-factorial route of @marcusbuffett's merged
Erdős 1100 normal-order proof (d11bab2e5cca11149ef46efd98a8acd1f654c894),
which credits @senamakel; here it is run through the von Mangoldt function and
Mathlib's summability of its non-prime part. We integrate the weighted prime count
over the logarithmic window and bound the errors from the cofactor harmonic sum
and the change of logarithmic weight. -/
section
open Finset Filter Real MeasureTheory
open scoped Topology ArithmeticFunction.vonMangoldt

private lemma mertens : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C := by
  let G (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n
  have G0 (n : ℕ) : 0 ≤ G n := by
    dsimp [G]; split_ifs <;> positivity
  have hG : Summable G := by
    simpa [ArithmeticFunction.vonMangoldt.residueClass, eq_iff_true_of_subsingleton] using
      ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  refine ⟨log 4 + log 2 + 4 + ∑' n, G n, fun x hx => ?_⟩
  let N := ⌊x⌋₊
  have N0 : 0 < N := Nat.floor_pos.mpr (by linarith)
  have Np : (0:ℝ) < N := by exact_mod_cast N0
  have F := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N
  simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply] at F
  have t : ∀ n ∈ Ioc 0 N, Λ n * ↑(N / n) ≤ N * (Λ n / n) ∧ N * (Λ n / n) - Λ n ≤ Λ n * ↑(N / n) := by
    intro n _
    have b : (N:ℝ) / n ≤ (N / n : ℕ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]; exact (Nat.lt_floor_add_one _).le
    have L : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    rw [mul_div_left_comm]
    exact ⟨mul_le_mul_of_nonneg_left Nat.cast_div_le L, by linarith [mul_le_mul_of_nonneg_left b L]⟩
  have up := sum_le_sum fun n hn => (t n hn).1
  have lo := sum_le_sum fun n hn => (t n hn).2
  rw [← mul_sum] at up
  rw [sum_sub_distrib, ← mul_sum] at lo
  have psi : ∑ n ∈ Ioc 0 N, Λ n ≤ (log 4 + 4) * N := by
    simpa [Chebyshev.psi] using Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have logs : ∑ n ∈ Ioc 0 N, log n ≤ N * log N := by
    simpa using sum_le_card_nsmul (Ioc 0 N) (fun n : ℕ => log n) (log N) fun n hn =>
      log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1) (by exact_mod_cast (mem_Ioc.mp hn).2)
  have stir : N * log N - N ≤ ∑ n ∈ Ioc 0 N, log n := by
    rw [← Ico_add_one_add_one_eq_Ioc, zero_add, ← log_prod fun n hn => Nat.cast_ne_zero.mpr (by simp at hn; omega),
      ← Nat.cast_prod, prod_Ico_id_eq_factorial]
    linarith [Stirling.le_log_factorial_stirling N0.ne', log_natCast_nonneg N,
      log_nonneg (show 1 ≤ 2 * π by linarith [pi_gt_three])]
  have S1 : ∑ n ∈ Ioc 0 N, Λ n / n ≤ log N + (log 4 + 4) :=
    le_of_mul_le_mul_left (by linarith) Np
  have S2 : log N - 1 ≤ ∑ n ∈ Ioc 0 N, Λ n / n :=
    le_of_mul_le_mul_left (by linarith) Np
  have split : ∑ n ∈ Ioc 0 N, Λ n / n = ∑ p ∈ Nat.primesLE N, log p / p + ∑ n ∈ Ioc 0 N, G n := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime <;> simp [G, h, ArithmeticFunction.vonMangoldt_apply_prime]
  have x1 : log N ≤ log x := log_le_log Np (Nat.floor_le (by linarith))
  have x2 : log x ≤ log 2 + log N := by
    rw [← log_mul two_ne_zero Np.ne']
    have : (1:ℝ) ≤ N := by exact_mod_cast N0
    exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x])
  have g1 := hG.sum_le_tsum (Ioc 0 N) fun n _ => G0 n
  have g0 := sum_nonneg (s := Ioc 0 N) fun n _ => G0 n
  have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  rw [abs_le]; constructor <;> linarith

private lemma first_moment {P : Finset ℕ} (x w : ℕ → ℝ) (T D : ℝ) (ht : 0 ≤ T)
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p < T)
    (approx : ∀ s ∈ Set.Icc 0 T, |(∑ p ∈ P.filter (fun p => x p<s), w p)-s| ≤ D) :
    |(∑ p ∈ P, x p*w p)-T^2/2| ≤ 2*T*D := by
  let f (p : ℕ) := {s | s ≤ x p}.indicator fun _ : ℝ => w p
  have fi (p : ℕ) : IntervalIntegrable (f p) volume 0 T :=
    ⟨intervalIntegrable_const.1.indicator measurableSet_Iic,
      intervalIntegrable_const.2.indicator measurableSet_Iic⟩
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 2*D)
    (f := fun s => ∑ p ∈ P, f p s - (T-s)) fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      have h1 := abs_le.mp (approx s ⟨hs.1.le,hs.2⟩)
      have h2 := abs_le.mp (approx T ⟨ht,le_rfl⟩)
      rw [filter_true_of_mem fun p hp => (hx p hp).2] at h2
      have e : ∑ p ∈ P, f p s = ∑ p ∈ P with ¬x p < s, w p := by
        simp [f,Set.indicator_apply,sum_filter]
      have := sum_filter_add_sum_filter_not P (fun p => x p < s) w
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith
  have fF : IntervalIntegrable (fun s => ∑ p ∈ P, f p s) volume 0 T := by
    simpa only [sum_fn] using IntervalIntegrable.sum P fun p _ => fi p
  rw [intervalIntegral.integral_sub fF ((continuous_sub_left T).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun p _ => fi p,
    sum_congr rfl (g := fun p => x p*w p) fun p hp => by
      rw [intervalIntegral.integral_indicator ⟨(hx p hp).1,(hx p hp).2.le⟩]; simp,
    intervalIntegral.integral_comp_sub_left (f := fun s => s) T, integral_id,
    Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at bd
  exact le_of_eq_of_le (by ring_nf) (bd.trans_eq (by ring))

private lemma estimate {C : ℝ} (hC : ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ C)
    (N : ℕ) (T : ℝ) (nt : 0 < (N:ℝ)) (t0 : 0 ≤ T)
    (nlarge : 2 ≤ exp (log N-T)) (large : T^2+2*T ≤ log N) :
    |(∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => log N-log p<T),(harmonic (N/p):ℝ)/p)*log N-T^2/2|
      ≤ 4*T*C+2*(T+2*C) := by
  set P := (Nat.primesLE N).filter (fun p : ℕ => log N-log p<T) with hP
  let x (p : ℕ) := log N-log p
  let w (p : ℕ) := log p/p
  have mem {p : ℕ} (hp : p ∈ P) : p.Prime ∧ log p ≤ log N ∧ x p<T := by
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    obtain ⟨pN,pr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨pr,log_le_log (by exact_mod_cast pr.pos) (by exact_mod_cast pN),ht⟩
  have m (s : ℝ) (hs : s ∈ Set.Icc 0 T) : |(∑ p ∈ P.filter (fun p => x p<s),w p)-s| ≤ 2*C := by
    rw [show P.filter (fun p => x p<s) = (Nat.primesLE N).filter (fun p => x p<s) by
      rw [hP,filter_filter]; exact filter_congr fun p _ => and_iff_right_of_imp fun h => h.trans_le hs.2]
    have v2 : 2 ≤ exp (log N-s) := nlarge.trans (exp_le_exp.mpr (by linarith [hs.2]))
    have vN : exp (log N-s) ≤ N := (exp_le_exp.mpr (sub_le_self _ hs.1)).trans_eq (exp_log nt)
    have rem : (Nat.primesLE N).filter (fun p => ¬x p<s) = Nat.primesLE ⌊exp (log N-s)⌋₊ := by
      ext p
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,and_right_comm]
      refine and_congr_left fun hp => ?_
      have p0 : (0:ℝ)<p := by exact_mod_cast hp.pos
      rw [Nat.le_floor_iff (exp_pos _).le,← log_le_iff_le_exp p0,le_sub_comm,not_lt]
      exact and_iff_right_of_imp fun h => by
        exact_mod_cast ((log_le_iff_le_exp p0).mp (le_sub_comm.mp h)).trans vN
    have parts := sum_filter_add_sum_filter_not (Nat.primesLE N) (fun p => x p<s) w
    rw [rem] at parts
    have big := abs_le.mp (hC N (v2.trans vN))
    rw [Nat.floor_natCast] at big
    have small := abs_le.mp (hC _ v2)
    rw [log_exp] at small
    rw [abs_le]
    constructor <;> linarith
  have W := abs_le.mp (first_moment x w T (2*C) t0
    (fun p hp => ⟨sub_nonneg.mpr (mem hp).2.1,(mem hp).2.2⟩) m)
  have mT := abs_le.mp (m T ⟨t0,le_rfl⟩)
  rw [filter_true_of_mem fun p hp => (mem hp).2.2] at mT
  have per (p : ℕ) (hp : p ∈ P) :
      x p*(log p/p) ≤ (harmonic (N/p):ℝ)/p*log N ∧
      (harmonic (N/p):ℝ)/p*log N ≤ x p*(log p/p)+2*(log p/p) := by
    obtain ⟨pr,l,hxt⟩ := mem hp
    have pp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    have lo := log_le_harmonic_floor ((N:ℝ)/p) (by positivity)
    have hi := harmonic_floor_le_one_add_log ((N:ℝ)/p) ((one_le_div pp).mpr ((log_le_log_iff pp nt).mp l))
    rw [Nat.floor_div_natCast,Nat.floor_natCast,log_div nt.ne' pp.ne'] at lo hi
    have xp : 0 ≤ x p := sub_nonneg.mpr l
    rw [div_mul_eq_mul_div,mul_div,mul_div,← add_div]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul lo l (log_natCast_nonneg p) (xp.trans lo)) pp.le,
      div_le_div_of_nonneg_right (by
        change _ ≤ (log N-log p)*log p+2*log p
        nlinarith only [mul_le_mul_of_nonneg_right hi (log_natCast_nonneg N),
          mul_self_le_mul_self xp hxt.le,large,hxt.le]) pp.le⟩
  have bot := sum_le_sum fun p hp => (per p hp).1
  have top := sum_le_sum fun p hp => (per p hp).2
  rw [← sum_mul] at bot top
  rw [sum_add_distrib,← mul_sum] at top
  have c0 := (abs_nonneg _).trans (hC 2 le_rfl)
  rw [abs_le]
  constructor <;> nlinarith only [W.1,W.2,mT.2,bot,top,c0,t0]

theorem OMA.solution : OMA.R_Erdos308_erdos_308_variants_croot_R1_H2_R1.H1 := by
  intro a a0 a2
  obtain ⟨C,hC⟩ := mertens
  let L (N : ℕ) := log (N:ℝ)
  let w (N : ℕ) := log (L N)
  have hl : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto w atTop atTop := tendsto_log_atTop.comp hl
  have c0 := (abs_nonneg _).trans (hC 2 le_rfl)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (hw.const_div_atTop (4*a*C+2*a+4*C))
  filter_upwards [hw.eventually_gt_atTop 60,hl.eventually_gt_atTop 0,eventually_gt_atTop 0] with N hw60 hL hn
  let T := a*w N
  have wp : 0 < w N := by linarith
  have tpos : 0 ≤ T := mul_nonneg a0.le wp.le
  have tsmall : T ≤ 2*w N := mul_le_mul_of_nonneg_right a2.le wp.le
  have ol := Real.pow_div_factorial_le_exp (w N) wp.le 3
  rw [show exp (w N) = L N from exp_log hL] at ol
  norm_num at ol
  have ol' : 10*(w N)^2 ≤ L N := by
    nlinarith only [ol,mul_le_mul_of_nonneg_right hw60.le (sq_nonneg (w N))]
  have big : T^2+2*T ≤ L N := by
    nlinarith only [ol',hw60,tsmall,mul_self_le_mul_self tpos tsmall]
  have two : 2 ≤ exp (L N-T) := le_trans (by nlinarith only [ol',hw60,tsmall]) (add_one_le_exp _)
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have est := estimate hC N T np tpos two big
  rw [show (Nat.primesLE N).filter (fun p : ℕ => (N:ℝ)<p*(log N)^a) =
      (Nat.primesLE N).filter (fun p : ℕ => log N-log p<T) from filter_congr fun p hp => by
    have pp : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    rw [← log_lt_log_iff np (mul_pos pp (rpow_pos_of_pos hL a)),log_mul pp.ne' (rpow_pos_of_pos hL a).ne',
      log_rpow hL,sub_lt_iff_lt_add']]
  change ‖_ / (w N)^2 - a^2/2‖ ≤ _
  rw [Real.norm_eq_abs,div_sub' (pow_ne_zero 2 wp.ne'),
    show (w N)^2*(a^2/2)=T^2/2 by dsimp [T]; ring,abs_div,abs_of_pos (pow_pos wp 2),
    div_le_div_iff₀ (pow_pos wp 2) wp]
  refine (mul_le_mul_of_nonneg_right est wp.le).trans ?_
  dsimp [T]
  nlinarith only [mul_nonneg (mul_nonneg c0 wp.le) (show 0 ≤ w N-1 by linarith)]
end
