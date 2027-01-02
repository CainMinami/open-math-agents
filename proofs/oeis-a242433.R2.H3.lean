import OMAReductions.R_oeis_a242433_R2
import Mathlib

/-!
Squarefree sums of two squares by Möbius inversion.
We normalize by sqrt(log n)/n. For t = floor(n/d²) positive we have
log n ≤ log t + 3d, giving an integrable majorant of order d^(-3/2).
-/

open Finset Filter ArithmeticFunction Asymptotics
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology
noncomputable section
namespace SquareTransfer

def R (m : ℕ) := ∃ x y : ℕ, m = x^2 + y^2
instance (m : ℕ) : Decidable (R m) := by unfold R; infer_instance

def S (m : ℕ) := Squarefree m ∧ ∀ p ∈ m.primeFactors, p % 4 = 1 ∨ p = 2
instance (m : ℕ) : Decidable (S m) := by unfold S; infer_instance

def B (n : ℕ) : ℝ := ((Icc 1 n).filter R).card
def D (n : ℕ) : ℝ := ((Icc 1 n).filter S).card

lemma repr_iff (m : ℕ) : R m ↔ ∀ p : ℕ, p.Prime → p%4 = 3 → Even (m.factorization p) := by
  unfold R
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp he
    by_cases h0 : m.factorization p = 0
    · simp [h0]
    rw [Nat.factorization_def _ hp]
    exact h p (by simpa [← Nat.support_factorization] using
      (Finsupp.mem_support_iff.mpr h0 : p ∈ m.factorization.support)) he
  · intro h p hp he
    have pr := Nat.prime_of_mem_primeFactors hp
    rw [← Nat.factorization_def _ pr]
    exact h p pr he

lemma scale_iff {d m : ℕ} (hd : 0 < d) (hm : 0 < m) : R (m*d^2) ↔ R m := by
  rw [repr_iff, repr_iff, Nat.factorization_mul hm.ne' (by positivity), Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.even_iff]
  exact forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => by omega

lemma sf_iff (m : ℕ) : Squarefree m ↔ Nat.floorRoot 2 m = 1 := by
  constructor
  · intro h
    exact Nat.isUnit_iff.mp (h _ (by rw [← sq]; exact Nat.floorRoot_pow_dvd))
  · intro h d hd
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h] at hd
    exact Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one hd)

lemma good_iff {m : ℕ} (hm : 0 < m) : S m ↔ Squarefree m ∧ R m := by
  rw [S, repr_iff]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h p hp he
    have hh : p ∉ m.primeFactors := fun hmem => by have := h p hmem; omega
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hh
    simp [hh]
  · intro h p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have hpos : m.factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    have := (Nat.squarefree_iff_factorization_le_one hm.ne').mp hs p
    have h3 : p%4 ≠ 3 := fun he => by obtain ⟨j,hj⟩ := h p pr he; omega
    have := pr.eq_two_or_odd
    omega

lemma scaled_count (n d : ℕ) (hd : 0 < d) :
    B (n/d^2) = (((Icc 1 n).filter R).filter (d^2 ∣ ·)).card := by
  unfold B
  congr 1
  apply card_bij (fun m _ => m*d^2)
  · intro m h
    obtain ⟨hm,r⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos lo (by positivity), (Nat.le_div_iff_mul_le (by positivity)).mp hi⟩,
      (scale_iff hd lo).mpr r⟩, dvd_mul_left _ _⟩
  · intro m _ k _ e
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d^2) e
  · intro k h
    obtain ⟨h, m, rfl⟩ := mem_filter.mp h
    rw [mul_comm] at h ⊢
    obtain ⟨h, r⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    have hm : 0 < m := Nat.pos_of_mul_pos_right lo
    exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,
      (Nat.le_div_iff_mul_le (by positivity)).mpr hi⟩, (scale_iff hd hm).mp r⟩, rfl⟩

lemma inversion (n : ℕ) : D n = ∑' d : ℕ, (μ d : ℝ) * B (n/d^2) := by
  rw [tsum_eq_sum (s := Icc 1 n)]
  · have eq (m : ℕ) (hm : m ∈ (Icc 1 n).filter R) :
        (∑ d ∈ Icc 1 n, if d^2 ∣ m then (μ d : ℝ) else 0) =
        if Squarefree m then (1:ℝ) else 0 := by
      obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hm).1
      have h0 := Nat.floorRoot_ne_zero.mpr (show 2 ≠ 0 ∧ m ≠ 0 by omega)
      have hd : (Icc 1 n).filter (· ^ 2 ∣ m) = (Nat.floorRoot 2 m).divisors := by
        ext d
        rw [mem_filter, mem_Icc, Nat.mem_divisors, Nat.pow_dvd_iff_dvd_floorRoot]
        refine ⟨fun h => ⟨h.2,h0⟩, fun h => ⟨?_,h.1⟩⟩
        have h1 := Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero h0)
        have h2 := Nat.le_of_dvd lo (Nat.pow_dvd_iff_dvd_floorRoot.mpr h.1)
        exact ⟨h1, by nlinarith⟩
      rw [← sum_filter, hd]
      simp only [sf_iff]
      have hμ : ∑ d ∈ (Nat.floorRoot 2 m).divisors, μ d =
          if Nat.floorRoot 2 m = 1 then 1 else 0 := by
        rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
      exact_mod_cast hμ
    have hset : (Icc 1 n).filter S = ((Icc 1 n).filter R).filter Squarefree := by
      ext m
      simp only [mem_filter]
      by_cases h : m ∈ Icc 1 n
      · simp [h, good_iff (mem_Icc.mp h).1, and_comm]
      · simp [h]
    unfold D
    rw [hset, ← sum_boole, sum_congr rfl (fun m hm => (eq m hm).symm), sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [scaled_count n d (mem_Icc.mp hd).1, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  · intro d hd
    have h : n / d^2 = 0 := by
      by_cases hz : d = 0
      · simp [hz]
      · apply Nat.div_eq_of_lt
        simp only [mem_Icc] at hd
        nlinarith [show n < d by omega]
    simp [h,B]


lemma series : ∑' d : ℕ, (μ d : ℝ) / (d:ℝ)^2 = 6 / Real.pi^2 := by
  have h := LSeries_one_mul_Lseries_moebius (s := (2:ℂ)) (by norm_num)
  rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  have e : (∑' d : ℕ, ((↑((μ d : ℝ) / (d:ℝ)^2)) : ℂ)) =
      LSeries (fun d => ↑(μ d)) 2 := by
    refine tsum_congr fun d => ?_
    by_cases hd : d = 0
    · simp [hd,LSeries.term]
    · norm_num [LSeries.term,hd]
  rw [e]
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination 6 * h

def weight (n d : ℕ) := B (n/d^2) * Real.sqrt (Real.log n) / (n:ℝ)

lemma log_bound {n d : ℕ} (ht : 0 < n/d^2) :
    Real.log n ≤ Real.log (n/d^2 : ℕ) + 3*d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
  have hn := lt_of_lt_of_le ht (Nat.div_le_self n (d^2))
  have h : n < (n/d^2+1)*d^2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hu : (n:ℝ) ≤ 2 * ↑(n/d^2 : ℕ) * (d:ℝ)^2 := by
    exact_mod_cast h.le.trans (Nat.mul_le_mul_right _ (by omega : n/d^2+1 ≤ 2*(n/d^2)))
  refine (Real.log_le_log (by positivity) hu).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))]

def normCount (f : ℕ → ℝ) (n : ℕ) := f n * Real.sqrt (Real.log n) / (n:ℝ)

lemma equiv {f : ℕ → ℝ} {K : ℝ} (hk : K ≠ 0) :
    f ~[atTop] (fun n : ℕ => K * (n:ℝ) / Real.sqrt (Real.log n)) ↔
    Tendsto (normCount f) atTop (𝓝 K) := by
  rw [isEquivalent_iff_tendsto_one]
  · have eq : f / (fun n : ℕ => K * (n:ℝ) / Real.sqrt (Real.log n)) =
        fun n => normCount f n / K := by
      ext n
      simp only [Pi.div_apply,normCount,div_eq_mul_inv,mul_inv,inv_inv]
      ring
    rw [eq]
    constructor
    · intro h
      simpa [hk] using h.mul_const K
    · intro h
      simpa [hk] using h.div_const K
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
    exact div_ne_zero (mul_ne_zero hk (by positivity)) (by positivity)

lemma fixed {K : ℝ} (h : Tendsto (normCount B) atTop (𝓝 K)) (d : ℕ) :
    Tendsto (fun n => (μ d : ℝ) * weight n d) atTop (𝓝 (K * ((μ d:ℝ) / (d:ℝ)^2))) := by
  by_cases hd : d = 0
  · simp [hd]
  let t (n : ℕ) := n / d^2
  have ht : Tendsto t atTop atTop := Nat.tendsto_div_const_atTop (pow_ne_zero 2 hd)
  have dn : 0 < (d:ℝ)^2 := by positivity
  have hr : Tendsto (fun n : ℕ => (t n:ℝ) / n) atTop (𝓝 (1 / (d:ℝ)^2)) := by
    have low := (tendsto_const_nhds (x := 1 / (d:ℝ)^2)).sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hl : n < (t n + 1)*d^2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
      have hl' : (n:ℝ) < ((t n:ℝ)+1)*(d:ℝ)^2 := by exact_mod_cast hl
      field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hu : (t n:ℝ)*(d:ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (d^2)
      field_simp
      linarith
  have hl : Tendsto (fun n : ℕ => Real.log n / Real.log (t n)) atTop (𝓝 1) := by
    have hl' := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((hr.log (by positivity)).div_atTop
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)))
    rw [sub_zero] at hl'
    refine hl'.congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n hn hn'
    have hlog := Real.log_pos (show 1 < (t n:ℝ) by exact_mod_cast hn)
    dsimp
    rw [Real.log_div (by positivity) (by positivity)]
    field_simp
    ring
  have lim := (((h.comp ht).mul hr).mul hl.sqrt).const_mul (μ d:ℝ)
  rw [Real.sqrt_one, mul_one, show (μ d:ℝ) * (K * (1 / (d:ℝ)^2)) =
    K * ((μ d:ℝ) / (d:ℝ)^2) by ring] at lim
  refine lim.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with n hn hn'
  have hlog := Real.log_pos (show 1 < (t n:ℝ) by exact_mod_cast hn)
  dsimp only [Function.comp_apply,normCount,weight]
  rw [Real.sqrt_div (Real.log_natCast_nonneg n)]
  unfold t at *
  field_simp

lemma major {C : ℝ} (hc : 0 ≤ C) (h : ∀ n, normCount B n ≤ C) (n d : ℕ) :
    ‖(μ d:ℝ) * weight n d‖ ≤ (C+2) * (1 / (d:ℝ)^(3/2:ℝ)) := by
  by_cases ht : n/d^2 = 0
  · have hb : B 0 = 0 := by simp [B]
    rw [weight,ht,hb,zero_mul,zero_div,mul_zero,norm_zero]
    positivity
  have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [e] at ht)
  let t := n/d^2
  have ht' : 0 < t := Nat.pos_of_ne_zero ht
  have hn := lt_of_lt_of_le ht' (Nat.div_le_self n (d^2))
  have hb : 0 ≤ B t := Nat.cast_nonneg _
  have hb' : B t ≤ (t:ℝ) := by
    unfold B
    exact_mod_cast (card_filter_le (Icc 1 t) R).trans (by simp)
  have hl : Real.sqrt (Real.log n) ≤ Real.sqrt (Real.log t) + 2 * Real.sqrt d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hu : Real.log n ≤ Real.log t + 3*d := log_bound ht'
    nlinarith [Real.sq_sqrt (Real.log_natCast_nonneg t), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (Real.sqrt_nonneg (Real.log t)) (Real.sqrt_nonneg (d:ℝ))]
  have hh : B t * Real.sqrt (Real.log t) ≤ C * t := (div_le_iff₀ (by positivity : 0 < (t:ℝ))).mp (h t)
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hμ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  rw [Real.norm_eq_abs,abs_mul,weight]
  change |(μ d:ℝ)| * |B t * Real.sqrt (Real.log n) / (n:ℝ)| ≤ _
  rw [abs_of_nonneg (by positivity : 0 ≤ B t * Real.sqrt (Real.log n) / (n:ℝ))]
  calc
    _ ≤ 1 * (B t * Real.sqrt (Real.log n) / (n:ℝ)) := by gcongr
    _ ≤ (C+2) * Real.sqrt d * t / (n:ℝ) := by
      rw [one_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ B t * (Real.sqrt (Real.log t) + 2 * Real.sqrt d) := by gcongr
        _ ≤ C * t + (t:ℝ) * (2 * Real.sqrt d) := by
          rw [mul_add]
          exact add_le_add hh (mul_le_mul_of_nonneg_right hb' (by positivity))
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hs) (Nat.cast_nonneg (α := ℝ) t)]
    _ ≤ (C+2) * Real.sqrt d * ((n:ℝ)/(d:ℝ)^2) / (n:ℝ) := by
      have hdiv : (t:ℝ) ≤ (n:ℝ)/(d:ℝ)^2 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_div_le
      gcongr
    _ = _ := by
      have hp : Real.sqrt d * (d:ℝ)^(3/2:ℝ) = (d:ℝ)^2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), show (1:ℝ)/2+3/2 = 2 by norm_num,
          Real.rpow_two]
      field_simp
      exact hp

theorem transfer {K : ℝ} (h : B ~[atTop] (fun n : ℕ => K * (n:ℝ) / Real.sqrt (Real.log n))) :
    D ~[atTop] (fun n : ℕ => 6 / Real.pi ^ 2 * K * (n:ℝ) / Real.sqrt (Real.log n)) := by
  have hb : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold B
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, 1, 0, by norm_num⟩⟩)
  have hk : K ≠ 0 := by
    obtain ⟨n,hn⟩ := (h.symm.eventually_pos hb).exists
    intro he
    simp [he] at hn
  have hl := (equiv hk).mp h
  apply (equiv (mul_ne_zero (by positivity : 6 / Real.pi ^ 2 ≠ 0) hk)).mpr
  obtain ⟨C,hC⟩ := hl.bddAbove_range
  have hc : 0 ≤ C := by simpa [normCount] using hC (Set.mem_range_self 0)
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left (C+2)
  have lim := tendsto_tsum_of_dominated_convergence
    (f := fun n d : ℕ => (μ d:ℝ)*weight n d)
    (g := fun d : ℕ => K*((μ d:ℝ)/ (d:ℝ)^2)) hs (fixed hl)
    (Eventually.of_forall (major hc (fun n => hC (Set.mem_range_self n))))
  rw [tsum_mul_left, series, mul_comm K] at lim
  refine lim.congr (fun n => ?_)
  rw [normCount,inversion,div_eq_mul_inv,← tsum_mul_right,← tsum_mul_right]
  refine tsum_congr fun d => ?_
  unfold weight
  ring

end SquareTransfer
end

theorem OMA.solution : OMA.R_oeis_a242433_R2.H3 := by
  intro K h
  exact SquareTransfer.transfer h


