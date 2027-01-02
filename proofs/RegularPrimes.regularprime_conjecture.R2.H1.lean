-- Credit: @CainMinami
import OMAReductions.R_RegularPrimes_regularprime_conjecture_R2
import Mathlib.NumberTheory.Chebyshev

namespace RegularPrimesR2H1

open Finset
open scoped ArithmeticFunction

private noncomputable def T (m : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 m, Real.log (k : ℝ)

private noncomputable def h (x : ℝ) : ℝ :=
  x * Real.log x - x

private noncomputable def chebE (m : ℕ) : ℝ :=
  T m - T (m / 2) - T (m / 3) - T (m / 5) + T (m / 30)

private noncomputable def chebA : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private def chebCoeff (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebCoeff_nonneg (q : ℕ) : 0 ≤ chebCoeff q := by
  unfold chebCoeff
  omega

private lemma chebCoeff_le_one (q : ℕ) : chebCoeff q ≤ 1 := by
  unfold chebCoeff
  omega

private lemma chebCoeff_eq_one {q : ℕ} (h1 : 1 ≤ q) (h5 : q ≤ 5) : chebCoeff q = 1 := by
  unfold chebCoeff
  omega

private lemma card_filter_dvd_Icc (m d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 m).filter (d ∣ ·)).card = m / d := by
  have hcard : (Icc 1 (m / d)).card = ((Icc 1 m).filter (d ∣ ·)).card := by
    refine Finset.card_bij (fun q _ => d * q) ?_ ?_ ?_
    · intro q hq
      simp only [mem_Icc, mem_filter] at hq ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d q⟩
      · nlinarith
      · exact (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le m d)
    · intro q₁ _ q₂ _ hq
      exact Nat.eq_of_mul_eq_mul_left (by omega) hq
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      obtain ⟨⟨hk1, hkm⟩, ⟨q, rfl⟩⟩ := hk
      refine ⟨q, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hq : q = 0 := by omega
        subst hq
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  rw [← hcard]
  simp

private lemma T_eq_sum_div_mul_vonMangoldt (m M : ℕ) (hM : m ≤ M) :
    T m = ∑ d ∈ Icc 1 M, ((m / d : ℕ) : ℝ) * Λ d := by
  have h1 : T m = ∑ k ∈ Icc 1 m, ∑ d ∈ Icc 1 m, if d ∣ k then Λ d else 0 := by
    unfold T
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hkm⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  have h2 : T m = ∑ d ∈ Icc 1 m, ((m / d : ℕ) : ℝ) * Λ d := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_dvd_Icc m d (mem_Icc.mp hd).1]
  rw [h2]
  refine Finset.sum_subset (Icc_subset_Icc_right hM) fun d hd hdm => ?_
  simp only [mem_Icc, not_and_or, not_le] at hd hdm
  have hmd : m < d := by omega
  rw [Nat.div_eq_of_lt hmd]
  simp

private lemma chebE_eq_sum (m : ℕ) :
    chebE m = ∑ d ∈ Icc 1 m, (chebCoeff (m / d) : ℝ) * Λ d := by
  unfold chebE
  rw [T_eq_sum_div_mul_vonMangoldt m m le_rfl,
    T_eq_sum_div_mul_vonMangoldt (m / 2) m (Nat.div_le_self m 2),
    T_eq_sum_div_mul_vonMangoldt (m / 3) m (Nat.div_le_self m 3),
    T_eq_sum_div_mul_vonMangoldt (m / 5) m (Nat.div_le_self m 5),
    T_eq_sum_div_mul_vonMangoldt (m / 30) m (Nat.div_le_self m 30)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h2 : m / 2 / d = m / d / 2 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h3 : m / 3 / d = m / d / 3 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h5 : m / 5 / d = m / d / 5 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h30 : m / 30 / d = m / d / 30 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [h2, h3, h5, h30]
  unfold chebCoeff
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_nat_eq_sum_Icc (m : ℕ) :
    Chebyshev.psi (m : ℝ) = ∑ d ∈ Icc 1 m, Λ d := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_Ioc, mem_Icc]
  omega

private lemma chebE_le_psi (m : ℕ) : chebE m ≤ Chebyshev.psi (m : ℝ) := by
  rw [chebE_eq_sum, psi_nat_eq_sum_Icc]
  refine Finset.sum_le_sum fun d _ => ?_
  have hc : (chebCoeff (m / d) : ℝ) ≤ 1 := by exact_mod_cast chebCoeff_le_one (m / d)
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_div_six_le_chebE (m : ℕ) :
    Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m / 6 : ℕ) : ℝ) ≤ chebE m := by
  rw [psi_nat_eq_sum_Icc, psi_nat_eq_sum_Icc, chebE_eq_sum]
  have hsub : Icc 1 (m / 6) ⊆ Icc 1 m := Icc_subset_Icc_right (Nat.div_le_self m 6)
  have hdiff :
      ∑ d ∈ Icc 1 m, Λ d - ∑ d ∈ Icc 1 (m / 6), Λ d = ∑ d ∈ Ioc (m / 6) m, Λ d := by
    have hs : Icc 1 (m / 6) ∪ Ioc (m / 6) m = Icc 1 m := by
      ext d
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hdisj : Disjoint (Icc 1 (m / 6)) (Ioc (m / 6) m) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [mem_Icc, mem_Ioc] at hd1 hd2
      omega
    rw [← hs, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have h1 : ∑ d ∈ Ioc (m / 6) m, Λ d = ∑ d ∈ Ioc (m / 6) m, (chebCoeff (m / d) : ℝ) * Λ d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [mem_Ioc] at hd
    have hq1 : 1 ≤ m / d := Nat.div_pos hd.2 (by omega)
    have hq5 : m / d ≤ 5 := by
      have : m < 6 * d := by omega
      have : m / d < 6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr this
      omega
    rw [chebCoeff_eq_one hq1 hq5]
    simp
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    simp only [mem_Ioc, mem_Icc] at hd ⊢
    omega
  · intro d _ _
    have hc : (0 : ℝ) ≤ chebCoeff (m / d) := by exact_mod_cast chebCoeff_nonneg (m / d)
    exact mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg

private lemma T_bounds {m : ℕ} (hm : 1 ≤ m) :
    h (m : ℝ) + 1 ≤ T m ∧ T m ≤ h (m : ℝ) + 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · unfold T h
      simp
    · have hk : 1 ≤ k + 1 := by omega
      obtain ⟨hl, hu⟩ := ih hk
      have hT : T (k + 2) = T (k + 1) + Real.log ((k + 2 : ℕ) : ℝ) := by
        unfold T
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      constructor
      · have hlog : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
            ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
        have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog hpos1.le
          have hsimp : ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = 1 := by
            rw [hcast]
            field_simp [hpos1.ne']
            ring
          linarith
        rw [hT]
        unfold h at hl ⊢
        rw [hcast] at hmul ⊢
        linarith
      · have hlog : Real.log (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤
            ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hmul : 1 ≤ ((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlog hpos2.le
          have hsimp : ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1) = -1 := by
            rw [hcast]
            field_simp [hpos2.ne']
            ring
          linarith
        rw [hT]
        unfold h at hu ⊢
        rw [hcast] at hmul ⊢
        linarith

private lemma h_diff_bounds {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    0 ≤ h v - h u ∧ h v - h u ≤ (v - u) * Real.log v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  constructor
  · have hlog : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    rw [Real.log_div hu0.ne' hv0.ne'] at hlog
    have hmul : v - u ≤ v * (Real.log v - Real.log u) := by
      have := mul_le_mul_of_nonneg_left hlog hv0.le
      have hsimp : v * (u / v - 1) = u - v := by field_simp [hv0.ne']
      linarith
    have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
    have hnonneg : 0 ≤ (v - u) * Real.log u := mul_nonneg (by linarith) hlogu
    unfold h
    linarith
  · have hlog : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at hlog
    have hmul : u * (Real.log v - Real.log u) ≤ v - u := by
      have := mul_le_mul_of_nonneg_left hlog hu0.le
      have hsimp : u * (v / u - 1) = v - u := by field_simp [hu0.ne']
      linarith
    unfold h
    linarith

private lemma T_div_bounds {m a : ℕ} (ha : 1 ≤ a) (hma : a ≤ m) :
    h ((m : ℝ) / (a : ℝ)) - Real.log (m : ℝ) + 1 ≤ T (m / a) ∧
    T (m / a) ≤ h ((m : ℝ) / (a : ℝ)) + 1 + Real.log (m : ℝ) := by
  have hq1 : 1 ≤ m / a := Nat.div_pos hma (by omega)
  obtain ⟨hl, hu⟩ := T_bounds hq1
  have ha0 : (0 : ℝ) < (a : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ ((m / a : ℕ) : ℝ) := by exact_mod_cast hq1
  have huv : ((m / a : ℕ) : ℝ) ≤ (m : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha0]
    exact_mod_cast Nat.div_mul_le_self m a
  have hvsub : (m : ℝ) / (a : ℝ) - ((m / a : ℕ) : ℝ) ≤ 1 := by
    have hlt : m < a * (m / a + 1) := by
      have := Nat.div_add_mod m a
      have := Nat.mod_lt m (show 0 < a by omega)
      nlinarith
    have hltR : (m : ℝ) < (a : ℝ) * (((m / a : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ ha0]
    linarith
  obtain ⟨hd0, hd1⟩ := h_diff_bounds hu1 huv
  have hvm : (m : ℝ) / (a : ℝ) ≤ (m : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact div_le_self (by positivity) ha1
  have hlogv : Real.log ((m : ℝ) / (a : ℝ)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by linarith) hvm
  have hlogq : Real.log ((m / a : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self m a)
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (ha.trans hma))
  have hd_le_logm : h ((m : ℝ) / (a : ℝ)) - h ((m / a : ℕ) : ℝ) ≤ Real.log (m : ℝ) := by
    calc h ((m : ℝ) / (a : ℝ)) - h ((m / a : ℕ) : ℝ)
        ≤ ((m : ℝ) / (a : ℝ) - ((m / a : ℕ) : ℝ)) * Real.log ((m : ℝ) / (a : ℝ)) := hd1
      _ ≤ 1 * Real.log (m : ℝ) := by
          have hlogv0 : 0 ≤ Real.log ((m : ℝ) / (a : ℝ)) := Real.log_nonneg (by linarith)
          exact mul_le_mul hvsub hlogv hlogv0 (by norm_num)
      _ = Real.log (m : ℝ) := one_mul _
  constructor <;> linarith

private lemma h_cheb_identity {x : ℝ} (hx : 0 < x) :
    h x - h (x / 2) - h (x / 3) - h (x / 5) + h (x / 30) = chebA * x := by
  unfold h chebA
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    have h1 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),
    Real.log_div hx.ne' (by norm_num),
    hlog30]
  ring

private lemma chebE_bounds {m : ℕ} (hm : 30 ≤ m) :
    chebA * (m : ℝ) - 5 * Real.log (m : ℝ) - 1 ≤ chebE m ∧
    chebE m ≤ chebA * (m : ℝ) + 5 * Real.log (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hl1, hu1⟩ := T_div_bounds (m := m) (a := 1) (by omega) (by omega)
  obtain ⟨hl2, hu2⟩ := T_div_bounds (m := m) (a := 2) (by omega) (by omega)
  obtain ⟨hl3, hu3⟩ := T_div_bounds (m := m) (a := 3) (by omega) (by omega)
  obtain ⟨hl5, hu5⟩ := T_div_bounds (m := m) (a := 5) (by omega) (by omega)
  obtain ⟨hl30, hu30⟩ := T_div_bounds (m := m) (a := 30) (by omega) hm
  simp only [Nat.cast_one, div_one, Nat.div_one] at hl1 hu1
  have hid := h_cheb_identity hm0
  unfold chebE
  push_cast at hl2 hu2 hl3 hu3 hl5 hu5 hl30 hu30
  constructor <;> linarith

private lemma cheb_const_gt_log2 :
    (37 / 36 : ℝ) * Real.log 2 ≤ (5 / 6 : ℝ) * chebA - Real.log 4 / 36 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    ring
  have hpow : (2 : ℝ) ^ 37 ≤ (2 : ℝ) ^ 12 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 37) ≤ Real.log ((2 : ℝ) ^ 12 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  unfold chebA
  linarith

private lemma theta_diff_eq_sum (n : ℕ) :
    Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Ioc n (2 * n)).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hs : Ioc 0 n ∪ Ioc n (2 * n) = Ioc 0 (2 * n) := by
    ext p
    simp only [mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (Ioc 0 n) (Ioc n (2 * n)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_Ioc] at hp1 hp2
    omega
  have hs' : ((Ioc 0 n).filter Nat.Prime) ∪ ((Ioc n (2 * n)).filter Nat.Prime) =
      (Ioc 0 (2 * n)).filter Nat.Prime := by
    rw [← Finset.filter_union, hs]
  have hdisj' : Disjoint ((Ioc 0 n).filter Nat.Prime) ((Ioc n (2 * n)).filter Nat.Prime) :=
    Finset.disjoint_filter_filter hdisj
  rw [← hs', Finset.sum_union hdisj']
  ring

private lemma theta_diff_le_card_mul_log (n : ℕ) :
    Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) ≤
      (((Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
  rw [theta_diff_eq_sum]
  calc ∑ p ∈ (Ioc n (2 * n)).filter Nat.Prime, Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Ioc n (2 * n)).filter Nat.Prime, Real.log ((2 * n : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_Ioc] at hp
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp.1.2)
    _ = (((Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma theta_diff_lower {n : ℕ} (hn : 180 ≤ n) :
    (37 / 36 : ℝ) * Real.log 2 * (n : ℝ) - 1 - 21 * Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
      Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) := by
  have h2n_ge : 30 ≤ 2 * n := by omega
  have hn_ge : 30 ≤ n := by omega
  have hn6_ge : 30 ≤ n / 6 := by omega
  have hn36_ge : 1 ≤ n / 36 := by omega
  have hpsi2n : chebA * ((2 * n : ℕ) : ℝ) - 5 * Real.log ((2 * n : ℕ) : ℝ) - 1 ≤
      Chebyshev.psi ((2 * n : ℕ) : ℝ) :=
    (chebE_bounds h2n_ge).1.trans (chebE_le_psi (2 * n))
  have hstep1 : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤
      chebA * (n : ℝ) + 5 * Real.log (n : ℝ) :=
    (psi_sub_psi_div_six_le_chebE n).trans (chebE_bounds hn_ge).2
  have hstep2 : Chebyshev.psi ((n / 6 : ℕ) : ℝ) - Chebyshev.psi ((n / 36 : ℕ) : ℝ) ≤
      chebA * ((n / 6 : ℕ) : ℝ) + 5 * Real.log ((n / 6 : ℕ) : ℝ) := by
    have hdiv : n / 6 / 6 = n / 36 := by rw [Nat.div_div_eq_div_mul]
    rw [← hdiv]
    exact (psi_sub_psi_div_six_le_chebE (n / 6)).trans (chebE_bounds hn6_ge).2
  have hstep3 : Chebyshev.psi ((n / 36 : ℕ) : ℝ) ≤
      Real.log 4 * ((n / 36 : ℕ) : ℝ) + 2 * Real.sqrt ((n / 36 : ℕ) : ℝ) * Real.log ((n / 36 : ℕ) : ℝ) :=
    Chebyshev.psi_le (by exact_mod_cast hn36_ge)
  have hA_nonneg : 0 ≤ chebA := by
    unfold chebA
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    positivity
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hn6_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 6
  have hn36_le : ((n / 36 : ℕ) : ℝ) ≤ (n : ℝ) / 36 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 36
  have hlog_n6 : Real.log ((n / 6 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 6)) (by exact_mod_cast Nat.div_le_self n 6)
  have hlog_n36 : Real.log ((n / 36 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 36)) (by exact_mod_cast Nat.div_le_self n 36)
  have hlog_n_le_2n : Real.log (n : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ 2 * n))
  have hlog_n36_nonneg : 0 ≤ Real.log ((n / 36 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn36_ge)
  have hlog_2n_nonneg : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have hsqrt_n36 : Real.sqrt ((n / 36 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self n 36)
  have hsqrt_n_ge_1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_2n_le : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : ((2 * n : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by push_cast; linarith
    calc Real.sqrt ((2 * n : ℕ) : ℝ)
        ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (n : ℝ) := by
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  have hstep2' : Chebyshev.psi ((n / 6 : ℕ) : ℝ) - Chebyshev.psi ((n / 36 : ℕ) : ℝ) ≤
      chebA * ((n : ℝ) / 6) + 5 * Real.log ((2 * n : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hn6_le hA_nonneg
    linarith
  have hstep3' : Chebyshev.psi ((n / 36 : ℕ) : ℝ) ≤
      Real.log 4 * ((n : ℝ) / 36) + 2 * Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hn36_le hlog4_nonneg
    have h2 : Real.sqrt ((n / 36 : ℕ) : ℝ) * Real.log ((n / 36 : ℕ) : ℝ) ≤
        Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) :=
      mul_le_mul hsqrt_n36 (hlog_n36.trans hlog_n_le_2n) hlog_n36_nonneg (Real.sqrt_nonneg _)
    linarith
  have hpsi_sub_theta : Chebyshev.psi ((2 * n : ℕ) : ℝ) - Chebyshev.theta ((2 * n : ℕ) : ℝ) ≤
      2 * Real.sqrt ((2 * n : ℕ) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have htheta_le_psi : Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) :=
    Chebyshev.theta_le_psi (n : ℝ)
  have hlog_le_sqrt_log : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    nlinarith
  have hsqrt2n_log : Real.sqrt ((2 * n : ℕ) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
      2 * Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsqrt_2n_le hlog_2n_nonneg
    linarith
  have hconst : (37 / 36 : ℝ) * Real.log 2 * (n : ℝ) ≤
      ((5 / 6 : ℝ) * chebA - Real.log 4 / 36) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right cheb_const_gt_log2 (by positivity)
  have hA2 : chebA * ((2 * n : ℕ) : ℝ) = 2 * chebA * (n : ℝ) := by push_cast; ring
  linarith

end RegularPrimesR2H1

theorem OMA.solution : OMA.R_RegularPrimes_regularprime_conjecture_R2.H1 := by
  unfold OMA.R_RegularPrimes_regularprime_conjecture_R2.H1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := 12240 / Real.log 2
  have hM_pos : 0 < M := div_pos (by norm_num) hlog2_pos
  refine ⟨max (max 180 (2 ^ 144)) ⌈M ^ 4⌉₊, fun n hn => ?_⟩
  have hn180 : 180 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pow : 2 ^ 144 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_M : ⌈M ^ 4⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hlog_ge : 144 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn_pow
  let t : ℝ := Real.sqrt (Real.sqrt ((2 * n : ℕ) : ℝ))
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = Real.sqrt ((2 * n : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = 2 * (n : ℝ) := by
    have h1 : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [h1, ht_sq, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have ht_ge_1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((2 * n : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have ht_pos : 0 < t := by linarith
  have ht_ge_M : M ≤ t := by
    have hM4 : M ^ 4 ≤ (n : ℝ) := (Nat.le_ceil (M ^ 4)).trans (by exact_mod_cast hn_M)
    have hM4_le : M ^ 4 ≤ t ^ 4 := by linarith
    by_contra hlt
    have hlt' : t < M := lt_of_not_ge hlt
    have h1 : t ^ 4 < M ^ 4 := pow_lt_pow_left₀ hlt' ht_nonneg (by norm_num)
    linarith
  have hlog2n_le_4t : Real.log ((2 * n : ℕ) : ℝ) ≤ 4 * t := by
    have h1 : Real.log ((2 * n : ℕ) : ℝ) = 4 * Real.log t := by
      have hcast : ((2 * n : ℕ) : ℝ) = t ^ 4 := by
        rw [ht4]
        push_cast
        ring
      rw [hcast, Real.log_pow]
      ring
    have h2 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hsqrtn_le_t2 : Real.sqrt (n : ℝ) ≤ t ^ 2 := by
    rw [ht_sq]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n ≤ 2 * n))
  have herr : 1 + 21 * Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
      (1 / 72 : ℝ) * Real.log 2 * (n : ℝ) := by
    have ht3_ge_1 : 1 ≤ t ^ 3 := one_le_pow₀ ht_ge_1
    have h1 : Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤ t ^ 2 * (4 * t) :=
      mul_le_mul hsqrtn_le_t2 hlog2n_le_4t (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n)))
        (by positivity)
    have h2 : 1 + 21 * Real.sqrt (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤ 85 * t ^ 3 := by
      nlinarith
    have h3 : 85 * t ^ 3 ≤ (Real.log 2 / 144) * t ^ 4 := by
      have hM_mul : 85 ≤ (Real.log 2 / 144) * t := by
        have hM_eq : (Real.log 2 / 144) * M = 85 := by
          dsimp only [M]
          field_simp [hlog2_pos.ne']
          norm_num
        have := mul_le_mul_of_nonneg_left ht_ge_M (by positivity : (0 : ℝ) ≤ Real.log 2 / 144)
        linarith
      have := mul_le_mul_of_nonneg_right hM_mul (by positivity : (0 : ℝ) ≤ t ^ 3)
      linarith
    have h4 : (Real.log 2 / 144) * t ^ 4 = (1 / 72 : ℝ) * Real.log 2 * (n : ℝ) := by
      rw [ht4]
      ring
    linarith
  have htheta_lower : (73 / 72 : ℝ) * Real.log 2 * (n : ℝ) ≤
      Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) := by
    have := RegularPrimesR2H1.theta_diff_lower hn180
    linarith
  have htheta_upper : Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) :=
    RegularPrimesR2H1.theta_diff_le_card_mul_log n
  have hlog2n_bound : Real.log ((2 * n : ℕ) : ℝ) ≤ (73 / 72 : ℝ) * (Nat.log 2 n : ℝ) * Real.log 2 := by
    have hlt : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      calc 2 * n < 2 * 2 ^ (Nat.log 2 n + 1) := by omega
        _ = 2 ^ (Nat.log 2 n + 2) := by ring
    have hle : Real.log ((2 * n : ℕ) : ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 2)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hlt.le)
      rwa [Real.log_pow] at h1
    have hlog_geR : (144 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_ge
    have hcast : ((Nat.log 2 n + 2 : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hle
    nlinarith
  have hlog2n_pos : 0 < Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
  have hkey : (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) *
        (Nat.log 2 n : ℝ) := by
    calc (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ)
        ≤ (n : ℝ) * ((73 / 72 : ℝ) * (Nat.log 2 n : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog2n_bound (by positivity)
      _ = ((73 / 72 : ℝ) * Real.log 2 * (n : ℝ)) * (Nat.log 2 n : ℝ) := by ring
      _ ≤ (Chebyshev.theta ((2 * n : ℕ) : ℝ) - Chebyshev.theta (n : ℝ)) * (Nat.log 2 n : ℝ) :=
          mul_le_mul_of_nonneg_right htheta_lower (by positivity)
      _ ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log ((2 * n : ℕ) : ℝ) *
            (Nat.log 2 n : ℝ) :=
          mul_le_mul_of_nonneg_right htheta_upper (by positivity)
  have hreal : (n : ℝ) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * (Nat.log 2 n : ℝ) := by
    have hkey' : (n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤
        ((((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * (Nat.log 2 n : ℝ)) *
          Real.log ((2 * n : ℕ) : ℝ) := by linarith
    exact le_of_mul_le_mul_right hkey' hlog2n_pos
  have hnat : n ≤ Nat.log 2 n * ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    have h1 : n ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card * Nat.log 2 n := by
      exact_mod_cast hreal
    simpa [mul_comm] using h1
  exact Nat.div_le_of_le_mul hnat
