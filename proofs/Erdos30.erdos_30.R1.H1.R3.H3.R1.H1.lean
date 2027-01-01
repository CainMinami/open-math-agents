import OMAReductions.R_Erdos30_erdos_30_R1_H1_R3_H3_R1
import Mathlib

-- Step Erdos30.erdos_30.R1.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R1.H1.R3.H3.R1
-- Credit: @vcheckk
-- Self-contained proof of the Montgomery-Soundararajan centered singular-series 2k-th moment upper bound
-- via Euler product truncation, finite-prime character expansion, edge-subset connected-component decomposition,
-- prime-indexed Montgomery-Vaughan Lemma 1 (Finset Cauchy-Schwarz induction), and elementary Chebyshev prime-sum bound.

namespace OMA.P_Erdos30_erdos_30_R1_H1_R3_H3_R1_H1

open Finset BigOperators


/-! ### Piece 6: Elementary Chebyshev bound on sum of 1/p for primes p <= y -/

lemma prod_primes_Ioc_dvd_centralBinom (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ Nat.centralBinom n := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  obtain ⟨hIoc, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hn_lt, hle_2n⟩ := Finset.mem_Ioc.mp hIoc
  exact hprime.dvd_choose hn_lt (by omega) hle_2n

lemma card_primes_Ioc_mul_log_le (n : ℕ) (hn : 2 ≤ n) :
    (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) * Real.log 4 := by
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hprod_le : (∏ p ∈ S, p) ≤ 4 ^ n := by
    have hdvd := prod_primes_Ioc_dvd_centralBinom n
    have hpos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
    exact (Nat.le_of_dvd hpos hdvd).trans (Nat.centralBinom_le_four_pow n)
  have hpow_le : n ^ S.card ≤ ∏ p ∈ S, p := by
    calc n ^ S.card = ∏ _p ∈ S, n := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp =>
          le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hnat : n ^ S.card ≤ 4 ^ n := hpow_le.trans hprod_le
  have hreal : ((n : ℝ) ^ S.card) ≤ (4 : ℝ) ^ n := by exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ S.card) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  exact hlog

lemma sum_inv_primes_Ioc_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log 4 / Real.log (n : ℝ) := by
  set S := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ (S.card : ℝ) / (n : ℝ) := by
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ S, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt : n < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast hlt.le)
      _ = (S.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  refine h1.trans ?_
  rw [div_le_div_iff₀ hn_pos hlog_pos, mul_comm (Real.log 4)]
  exact card_primes_Ioc_mul_log_le n hn

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add_right ih _)

lemma sum_inv_primes_le_dyadic (y : ℕ) (hy : 2 ≤ y) :
    (∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      5 / 2 + 2 * Real.log ((Nat.log 2 y : ℝ) + 1) := by
  set L := Nat.log 2 y
  have hL_ge : 1 ≤ L := by
    rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : y ≠ 0)]
    omega
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Finset.Icc 1 L).biUnion (fun m => (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hp_lt, hprime⟩ := Finset.mem_filter.mp hp
    have hp_le_y : p ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_lt)
    have hp2 : 2 ≤ p := hprime.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp_gt2
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      set m := Nat.log 2 (p - 1)
      have hm_le : 2 ^ m ≤ p - 1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      have hm_gt : p - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      have hm1 : 1 ≤ m := by
        rw [Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega : p - 1 ≠ 0)]
        omega
      have hmL : m ≤ L := Nat.log_mono_right (by omega : p - 1 ≤ y)
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmL⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, hprime⟩⟩
      have : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
      omega
  have hsum_le :
      (∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (1 : ℝ) / 2 + ∑ m ∈ Finset.Icc 1 L,
        ∑ p ∈ (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc (∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Finset.Icc 1 L).biUnion
            (fun m => (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 L).biUnion
            (fun m => (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ (1 : ℝ) / 2 + ∑ m ∈ Finset.Icc 1 L,
            ∑ p ∈ (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hdyad : ∀ m ∈ Finset.Icc 1 L,
      (∑ p ∈ (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        2 / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    have h := sum_inv_primes_Ioc_le (2 ^ m) h2m
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlog2m : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlog4, hlog2m, mul_div_mul_right _ _ hlog2_pos.ne'] at h
    exact h
  have hharm : (∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log ((L : ℝ) + 1) := by
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlog_step : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
          rw [← Real.log_div hkp1_pos.ne' hk_pos.ne']
          have hinv : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
          have hneg : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          rw [hneg] at hinv
          have halg : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
            field_simp; ring
          linarith
        push_cast
        linarith
    have h1 := hstep L hL_ge
    have h2 : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsum2 : (1 : ℝ) / 2 + ∑ m ∈ Finset.Icc 1 L,
      ∑ p ∈ (Finset.Ioc (2 ^ m) (2 * 2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + ∑ m ∈ Finset.Icc 1 L, 2 / (m : ℝ) :=
    add_le_add_right (Finset.sum_le_sum hdyad) _
  calc (∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      ≤ 1 / 2 + ∑ m ∈ Finset.Icc 1 L, 2 / (m : ℝ) := hsum_le.trans hsum2
    _ = 1 / 2 + 2 * ∑ m ∈ Finset.Icc 1 L, (1 : ℝ) / (m : ℝ) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 1 / 2 + 2 * (1 + Real.log ((L : ℝ) + 1)) := by linarith
    _ = 5 / 2 + 2 * Real.log ((L : ℝ) + 1) := by ring

lemma prod_one_add_div_prime_le (y : ℕ) (hy : 2 ≤ y) (A : ℝ) (hA : 0 ≤ A) :
    (∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, (1 + A / (p : ℝ))) ≤
      Real.exp (5 * A / 2) * ((Nat.log 2 y : ℝ) + 1) ^ (2 * A) := by
  set P := (Finset.range (y + 1)).filter Nat.Prime
  have h1 : (∏ p ∈ P, (1 + A / (p : ℝ))) ≤ Real.exp (∑ p ∈ P, A / (p : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (A / (p : ℝ))]
  have h2 : (∑ p ∈ P, A / (p : ℝ)) ≤ A * (5 / 2 + 2 * Real.log ((Nat.log 2 y : ℝ) + 1)) := by
    have : (∑ p ∈ P, A / (p : ℝ)) = A * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (sum_inv_primes_le_dyadic y hy) hA
  have h3 : Real.exp (A * (5 / 2 + 2 * Real.log ((Nat.log 2 y : ℝ) + 1))) =
      Real.exp (5 * A / 2) * ((Nat.log 2 y : ℝ) + 1) ^ (2 * A) := by
    have hpos : (0 : ℝ) < (Nat.log 2 y : ℝ) + 1 := by positivity
    rw [show A * (5 / 2 + 2 * Real.log ((Nat.log 2 y : ℝ) + 1)) =
        5 * A / 2 + Real.log ((Nat.log 2 y : ℝ) + 1) * (2 * A) by ring]
    rw [Real.exp_add, Real.rpow_def_of_pos hpos]
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3.le)

/-! ### Piece 1: Euler product truncation for series D -/

noncomputable def localFactor (D : Finset ℕ) (p : ℕ) : ℝ :=
  (1 - ((D.image fun j => j % p).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ D.card

lemma one_sub_mul_le_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    rw [pow_succ]
    push_cast
    nlinarith [sq_nonneg x]

lemma one_sub_pow_sub_one_sub_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m - (1 - (m : ℝ) * x) ≤ (m : ℝ) ^ 2 * x ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - x) ^ (k + 1) - (1 - ((k + 1 : ℕ) : ℝ) * x) =
        ((1 - x) ^ k - (1 - (k : ℝ) * x)) * (1 - x) + (k : ℝ) * x ^ 2 := by
      push_cast; ring
    rw [h2]
    have hnn : 0 ≤ (1 - x) ^ k - (1 - (k : ℝ) * x) := by
      linarith [one_sub_mul_le_one_sub_pow hx0 hx1 k]
    have h3 : ((1 - x) ^ k - (1 - (k : ℝ) * x)) * (1 - x) ≤ (k : ℝ) ^ 2 * x ^ 2 * 1 := by
      calc ((1 - x) ^ k - (1 - (k : ℝ) * x)) * (1 - x)
          ≤ ((k : ℝ) ^ 2 * x ^ 2) * (1 - x) := mul_le_mul_of_nonneg_right ih h1
        _ ≤ ((k : ℝ) ^ 2 * x ^ 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    nlinarith [sq_nonneg x]

lemma localFactor_bounds_of_gt {D : Finset ℕ} {H y p : ℕ}
    (hD : D ⊆ Finset.range H) (hHy : H ≤ y) (hry : 2 * D.card ≤ y)
    (hp : p.Prime) (hpy : y < p) :
    1 - 2 * (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ localFactor D p ∧ localFactor D p ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have himg : (D.image fun j => j % p).card = D.card := by
    refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
    have ha' : a < p := lt_of_lt_of_le (Finset.mem_range.mp (hD ha)) (hHy.trans hpy.le)
    have hb' : b < p := lt_of_lt_of_le (Finset.mem_range.mp (hD hb)) (hHy.trans hpy.le)
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
  unfold localFactor
  rw [himg]
  set x : ℝ := 1 / (p : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := div_le_one_of_le₀ (by linarith) hp_pos.le
  have hmx : (D.card : ℝ) * x ≤ 1 / 2 := by
    have : 2 * (D.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hry.trans hpy.le)
    rw [show (D.card : ℝ) * x = (D.card : ℝ) / (p : ℝ) by ring]
    rw [div_le_iff₀ hp_pos]; linarith
  have hbern : 1 - (D.card : ℝ) * x ≤ (1 - x) ^ D.card :=
    one_sub_mul_le_one_sub_pow hx0 hx1 D.card
  have hden_ge : (1 : ℝ) / 2 ≤ (1 - x) ^ D.card := by linarith
  have hden_pos : 0 < (1 - x) ^ D.card := by linarith
  have hnum_eq : (1 - (D.card : ℝ) / (p : ℝ)) = 1 - (D.card : ℝ) * x := by ring
  rw [hnum_eq]
  constructor
  · rw [le_div_iff₀ hden_pos]
    have hdiff := one_sub_pow_sub_one_sub_mul_le hx0 hx1 D.card
    have hsq : (D.card : ℝ) ^ 2 * x ^ 2 = (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
      unfold x; ring
    rw [hsq] at hdiff
    have hmul : (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤
        (2 * (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2) * (1 - x) ^ D.card := by
      have hnn : 0 ≤ (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := by positivity
      have h2 : 2 * (D.card : ℝ) ^ 2 / (p : ℝ) ^ 2 = 2 * ((D.card : ℝ) ^ 2 / (p : ℝ) ^ 2) := by ring
      rw [h2]; nlinarith
    linarith
  · exact (div_le_one hden_pos).mpr hbern

lemma sum_inv_sq_tail_le (y : ℕ) (hy : 1 ≤ y) :
    (∑' p : {p : Nat.Primes // y < p.val}, (1 : ℝ) / (p.val : ℝ) ^ 2) ≤ 1 / (y : ℝ) := by
  have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / ((n + y + 1 : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (fun a b (hab : a + y + 1 = b + y + 1) => by omega)
    exact h.congr fun n => by simp [Function.comp_apply]
  have htele : HasSum (fun n : ℕ => (1 : ℝ) / ((n + y : ℕ) : ℝ) - 1 / ((n + y + 1 : ℕ) : ℝ))
      (1 / (y : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + y : ℕ) : ℝ) - 1 / ((n + y + 1 : ℕ) : ℝ))) =
          1 / (y : ℝ) - 1 / ((N + y : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N + y : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat y)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h1 : (0 : ℝ) < ((n + y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + y)
      have h2 : ((n + y : ℕ) : ℝ) ≤ ((n + y + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + y ≤ n + y + 1)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hcomp_le : ∀ n : ℕ, (1 : ℝ) / ((n + y + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + y : ℕ) : ℝ) - 1 / ((n + y + 1 : ℕ) : ℝ) := by
    intro n
    have ha : (0 : ℝ) < ((n + y : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + y)
    have hb : (0 : ℝ) < ((n + y + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + y + 1)
    have hdiff : ((n + y + 1 : ℕ) : ℝ) - ((n + y : ℕ) : ℝ) = 1 := by push_cast; ring
    have hsub : 1 / ((n + y : ℕ) : ℝ) - 1 / ((n + y + 1 : ℕ) : ℝ) =
        1 / (((n + y : ℕ) : ℝ) * ((n + y + 1 : ℕ) : ℝ)) := by
      rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hdiff]
    rw [hsub, sq]
    exact one_div_le_one_div_of_le (mul_pos ha hb)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + y ≤ n + y + 1)) hb.le)
  have htsum_nat : (∑' n : ℕ, (1 : ℝ) / ((n + y + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (y : ℝ) := by
    calc (∑' n : ℕ, (1 : ℝ) / ((n + y + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑' n : ℕ, (1 / ((n + y : ℕ) : ℝ) - 1 / ((n + y + 1 : ℕ) : ℝ)) :=
          hsum_nat.tsum_le_tsum hcomp_le htele.summable
      _ = 1 / (y : ℝ) := htele.tsum_eq
  let emb : {p : Nat.Primes // y < p.val} → ℕ := fun p => p.val.val - (y + 1)
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    have ha := a.property; have hb := b.property
    dsimp [emb] at hab
    omega
  have hemb_eq : ∀ p : {p : Nat.Primes // y < p.val},
      (1 : ℝ) / (p.val.val : ℝ) ^ 2 = (1 : ℝ) / ((emb p + y + 1 : ℕ) : ℝ) ^ 2 := by
    intro p
    have hp := p.property
    congr 2; exact_mod_cast (show p.val.val = emb p + y + 1 by dsimp [emb]; omega)
  simp_rw [hemb_eq]
  have hsub_le : (∑' p : {p : Nat.Primes // y < p.val}, (1 : ℝ) / ((emb p + y + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, (1 : ℝ) / ((n + y + 1 : ℕ) : ℝ) ^ 2 :=
    (hsum_nat.comp_injective hemb_inj).tsum_le_tsum_of_inj emb hemb_inj
      (fun _ _ => by positivity) (fun _ => le_rfl) hsum_nat
  exact hsub_le.trans htsum_nat

lemma tprod_localFactor_truncation {D : Finset ℕ} {H y : ℕ}
    (hD : D ⊆ Finset.range H) (hHy : H ≤ y) (hry : 2 * D.card ≤ y) (hy : 1 ≤ y)
    (hsq : 4 * (D.card : ℝ) ^ 2 / (y : ℝ) ≤ 1) :
    let P := (Finset.range (y + 1)).filter Nat.Prime
    let finProd := ∏ p ∈ P, localFactor D p
    |(∏' p : Nat.Primes, localFactor D p.val) - finProd| ≤
      finProd * (4 * (D.card : ℝ) ^ 2 / (y : ℝ)) := by
  intro P finProd
  let s : Finset Nat.Primes :=
    P.attach.image fun p => (⟨p.val, (Finset.mem_filter.mp p.property).2⟩ : Nat.Primes)
  have hs_iff : ∀ p : Nat.Primes, p ∈ s ↔ p.val ≤ y := by
    intro p
    constructor
    · intro hp
      obtain ⟨q, -, hqp⟩ := Finset.mem_image.mp hp
      have hqv : q.val = p.val := congrArg Subtype.val hqp
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp q.property).1
      omega
    · intro hle
      refine Finset.mem_image.mpr ⟨⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p.property⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext rfl
  have hprod_s : (∏ p ∈ s, localFactor D p.val) = finProd := by
    unfold finProd
    symm
    refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_filter.mp hp).2⟩ : Nat.Primes)) ?_ ?_ ?_ ?_
    · intro p hp
      refine (hs_iff ⟨p, (Finset.mem_filter.mp hp).2⟩).mpr ?_
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Nat.lt_succ_iff.mp hlt
    · intro a _ b _ hab
      exact congrArg Subtype.val hab
    · intro b hb
      have hle := (hs_iff b).mp hb
      exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), b.property⟩, Subtype.ext rfl⟩
    · intro _ _; rfl
  let g : {p : Nat.Primes // y < p.val} → ℝ := fun p => localFactor D p.val.val
  have hg_bounds : ∀ p : {p : Nat.Primes // y < p.val},
      1 - 2 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2 ≤ g p ∧ g p ≤ 1 := fun p =>
    localFactor_bounds_of_gt hD hHy hry p.val.property p.property
  have hg_ge_half : ∀ p : {p : Nat.Primes // y < p.val}, (1 : ℝ) / 2 ≤ g p := by
    intro p
    have hb := (hg_bounds p).1
    have hpy : (y : ℝ) < (p.val.val : ℝ) := by exact_mod_cast p.property
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have h1 : 2 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2 ≤ 2 * (D.card : ℝ) ^ 2 / (y : ℝ) := by
      have hp_ge_y : (y : ℝ) ≤ (p.val.val : ℝ) ^ 2 := by
        have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hy_pos hp_ge_y
    have hhalf : 2 * (D.card : ℝ) ^ 2 / (y : ℝ) ≤ 1 / 2 := by
      have : 4 * (D.card : ℝ) ^ 2 / (y : ℝ) = 2 * (2 * (D.card : ℝ) ^ 2 / (y : ℝ)) := by ring
      linarith
    linarith
  have hlog_bounds : ∀ p : {p : Nat.Primes // y < p.val},
      -(4 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2) ≤ Real.log (g p) ∧ Real.log (g p) ≤ 0 := by
    intro p
    have hgp := hg_ge_half p
    have hg1 := (hg_bounds p).2
    have hgpos : 0 < g p := by linarith
    constructor
    · have hinv : Real.log ((g p)⁻¹) ≤ (g p)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hgpos)
      rw [Real.log_inv] at hinv
      have hsub : (g p)⁻¹ - 1 ≤ 2 * (1 - g p) := by
        have hmul : (g p)⁻¹ * g p = 1 := inv_mul_cancel₀ hgpos.ne'
        nlinarith
      have hlb := (hg_bounds p).1
      have h4 : 4 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2 =
          2 * (2 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2) := by ring
      linarith
    · exact Real.log_nonpos hgpos.le hg1
  have hval_inj : Function.Injective (fun p : {p : Nat.Primes // y < p.val} => p.val.val) :=
    fun a b hab => Subtype.ext (Subtype.ext hab)
  have hsum_inv2 : Summable (fun p : {p : Nat.Primes // y < p.val} => (1 : ℝ) / (p.val.val : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective hval_inj
    exact h.congr fun p => by simp [Function.comp_apply]
  have hsum_log : Summable (fun p : {p : Nat.Primes // y < p.val} => Real.log (g p)) := by
    refine Summable.of_norm_bounded (g := fun p => 4 * (D.card : ℝ) ^ 2 * ((1 : ℝ) / (p.val.val : ℝ) ^ 2))
      (hsum_inv2.mul_left _) ?_
    intro p
    have ⟨hl, hu⟩ := hlog_bounds p
    rw [Real.norm_eq_abs, abs_of_nonpos hu]
    have : 4 * (D.card : ℝ) ^ 2 * (1 / (p.val.val : ℝ) ^ 2) = 4 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2 := by ring
    linarith
  set L := ∑' p : {p : Nat.Primes // y < p.val}, Real.log (g p)
  have htail_hasProd : HasProd g (Real.exp L) := by
    have hhs : HasSum (fun p => Real.log (g p)) L := hsum_log.hasSum
    have htend : Filter.Tendsto (fun t : Finset {p : Nat.Primes // y < p.val} =>
        Real.exp (∑ p ∈ t, Real.log (g p))) Filter.atTop (nhds (Real.exp L)) :=
      (Real.continuous_exp.tendsto L).comp hhs
    refine htend.congr fun t => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => Real.exp_log (by linarith [hg_ge_half p])
  have hfull_hasProd : HasProd (fun p : Nat.Primes => localFactor D p.val) (finProd * Real.exp L) := by
    rw [HasProd, ← hprod_s]
    have htend_mul : Filter.Tendsto (fun t : Finset {p : Nat.Primes // y < p.val} =>
        (∏ p ∈ s, localFactor D p.val) * (∏ p ∈ t, g p)) Filter.atTop
        (nhds ((∏ p ∈ s, localFactor D p.val) * Real.exp L)) :=
      htail_hasProd.const_mul _
    let toTail (t : Finset Nat.Primes) : Finset {p : Nat.Primes // y < p.val} :=
      (t \ s).attach.image fun p => ⟨p.val, by
        have hns := (Finset.mem_sdiff.mp p.property).2
        have h := mt (hs_iff p.val).mpr hns
        omega⟩
    have htoTail_tend : Filter.Tendsto toTail Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨s ∪ b.image Subtype.val, fun t ht => ?_⟩
      intro x hx
      refine Finset.mem_image.mpr ⟨⟨x.val, Finset.mem_sdiff.mpr
        ⟨ht (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)), by
          rw [hs_iff]; exact not_le.mpr x.property⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hcomp := htend_mul.comp htoTail_tend
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    dsimp only [Function.comp_apply]
    have hsplit : (∏ p ∈ t, localFactor D p.val) =
        (∏ p ∈ s, localFactor D p.val) * (∏ p ∈ t \ s, localFactor D p.val) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hst]
    rw [hsplit]
    congr 1
    symm
    refine Finset.prod_bij (fun p hp => (⟨p, by
        have hns := (Finset.mem_sdiff.mp hp).2
        have h := mt (hs_iff p).mpr hns; omega⟩ : {p : Nat.Primes // y < p.val})) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro a _ b _ hab; exact congrArg Subtype.val hab
    · intro b hb
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨q.val, q.property, Subtype.ext rfl⟩
    · intro _ _; rfl
  rw [hfull_hasProd.tprod_eq]
  have hfin_nn : 0 ≤ finProd := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hprime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
    unfold localFactor
    have hden : 0 < (1 - 1 / (p : ℝ)) ^ D.card := pow_pos (by
      rw [sub_pos, div_lt_one hp_pos]; exact hp_gt1) _
    refine div_nonneg ?_ hden.le
    have hcard_le : (D.image fun j => j % p).card ≤ p := by
      calc (D.image fun j => j % p).card
          ≤ (Finset.range p).card := Finset.card_le_card fun x hx => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Nat.mod_lt j hprime.pos)
        _ = p := Finset.card_range p
    have : ((D.image fun j => j % p).card : ℝ) / (p : ℝ) ≤ 1 :=
      (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
    linarith
  have hL_le0 : L ≤ 0 := tsum_nonpos fun p => (hlog_bounds p).2
  have hL_ge : -(4 * (D.card : ℝ) ^ 2 / (y : ℝ)) ≤ L := by
    have h1 : (∑' p : {p : Nat.Primes // y < p.val}, -(4 * (D.card : ℝ) ^ 2 * ((1 : ℝ) / (p.val.val : ℝ) ^ 2))) ≤ L := by
      refine Summable.tsum_le_tsum (fun p => ?_) ((hsum_inv2.mul_left _).neg) hsum_log
      have hlb := (hlog_bounds p).1
      have : 4 * (D.card : ℝ) ^ 2 * (1 / (p.val.val : ℝ) ^ 2) = 4 * (D.card : ℝ) ^ 2 / (p.val.val : ℝ) ^ 2 := by ring
      linarith
    rw [tsum_neg, tsum_mul_left] at h1
    have htail := sum_inv_sq_tail_le y hy
    have hmul : 4 * (D.card : ℝ) ^ 2 * (∑' p : {p : Nat.Primes // y < p.val}, (1 : ℝ) / (p.val.val : ℝ) ^ 2) ≤
        4 * (D.card : ℝ) ^ 2 * (1 / (y : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    linarith [show 4 * (D.card : ℝ) ^ 2 * (1 / (y : ℝ)) = 4 * (D.card : ℝ) ^ 2 / (y : ℝ) by ring]
  have hexp_le1 : Real.exp L ≤ 1 := Real.exp_le_one_iff.mpr hL_le0
  have hexp_ge : 1 - 4 * (D.card : ℝ) ^ 2 / (y : ℝ) ≤ Real.exp L := by
    linarith [Real.add_one_le_exp L]
  rw [show finProd * Real.exp L - finProd = -(finProd * (1 - Real.exp L)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hfin_nn (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) hfin_nn



/-! ### Piece 4A: Complex characters, geometric sum bound, and L2 bound on FBound -/

noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_int (z : ℤ) : eChar (z : ℝ) = 1 := by
  unfold eChar
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(z : ℝ) = (z : ℂ) * (2 * ↑Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

lemma eChar_add_int (x : ℝ) (z : ℤ) : eChar (x + z) = eChar x := by
  rw [eChar_add, eChar_int, mul_one]

lemma eChar_nat_mul (n : ℕ) (x : ℝ) : eChar ((n : ℝ) * x) = (eChar x) ^ n := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eChar_eq_one_iff (x : ℝ) : eChar x = 1 ↔ Int.fract x = 0 := by
  unfold eChar
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hx : (x : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    have hxr : x = (n : ℝ) := by exact_mod_cast hx
    rw [hxr, Int.fract_intCast]
  · intro h
    have hxr : x = (⌊x⌋ : ℝ) := by linarith [Int.fract_add_floor x]
    refine ⟨⌊x⌋, ?_⟩
    conv_lhs => rw [hxr]
    push_cast; ring

noncomputable def eSum (H : ℕ) (α : ℝ) : ℂ :=
  ∑ d ∈ Finset.range H, eChar ((d : ℝ) * α)

lemma norm_eSum_le_card (H : ℕ) (α : ℝ) : ‖eSum H α‖ ≤ (H : ℝ) := by
  unfold eSum
  calc ‖∑ d ∈ Finset.range H, eChar ((d : ℝ) * α)‖
      ≤ ∑ d ∈ Finset.range H, ‖eChar ((d : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _d ∈ Finset.range H, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eChar _
    _ = (H : ℝ) := by simp

lemma norm_eChar_sub_one (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖eChar t - 1‖ = 2 * Real.sin (Real.pi * t) := by
  have h1 : eChar t - 1 = eChar (t / 2) * (eChar (t / 2) - eChar (-(t / 2))) := by
    rw [mul_sub, ← eChar_add, ← eChar_add]
    have hsum : t / 2 + t / 2 = t := by ring
    have hzero : t / 2 + -(t / 2) = 0 := by ring
    rw [hsum, hzero, eChar_zero]
  have h2 : eChar (t / 2) - eChar (-(t / 2)) = 2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) := by
    unfold eChar
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    have ha : (2 : ℂ) * ↑Real.pi * Complex.I * ((t : ℂ) / 2) = (↑Real.pi * (t : ℂ)) * Complex.I := by ring
    have hb : (2 : ℂ) * ↑Real.pi * Complex.I * -((t : ℂ) / 2) = -(↑Real.pi * (t : ℂ) * Complex.I) := by ring
    rw [ha, hb]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
    linear_combination (Complex.exp (↑Real.pi * ↑t * Complex.I) -
      Complex.exp (-(↑Real.pi * ↑t * Complex.I))) * Complex.I_sq
  rw [h1, h2, norm_mul, norm_eChar, one_mul, norm_mul, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]

lemma two_mul_min_le_sin_pi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  by_cases h : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have hle := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * t)
      (by nlinarith [Real.pi_pos] : Real.pi * t ≤ Real.pi / 2)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    linarith
  · push Not at h
    rw [min_eq_right (by linarith)]
    have hsym : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    rw [hsym]
    have hle := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 - t))
      (by nlinarith [Real.pi_pos] : Real.pi * (1 - t) ≤ Real.pi / 2)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
    linarith

noncomputable def FBound (H : ℕ) (α : ℝ) : ℝ :=
  if Int.fract α = 0 then 0
  else min (H : ℝ) (1 / (2 * min (Int.fract α) (1 - Int.fract α)))

lemma FBound_nonneg (H : ℕ) (α : ℝ) : 0 ≤ FBound H α := by
  unfold FBound
  split_ifs with h
  · exact le_rfl
  · refine le_min (by positivity) ?_
    have hf0 : 0 < Int.fract α := lt_of_le_of_ne (Int.fract_nonneg α) (Ne.symm h)
    have hf1 : 0 < 1 - Int.fract α := by linarith [Int.fract_lt_one α]
    have hm : 0 < min (Int.fract α) (1 - Int.fract α) := lt_min hf0 hf1
    positivity

lemma FBound_add_int (H : ℕ) (α : ℝ) (z : ℤ) : FBound H (α + z) = FBound H α := by
  simp [FBound, Int.fract_add_intCast]

lemma FBound_periodic (H : ℕ) {α β : ℝ} (h : ∃ z : ℤ, α = β + z) :
    FBound H α = FBound H β := by
  rcases h with ⟨z, rfl⟩
  exact FBound_add_int H β z

lemma norm_eSum_le_FBound (H : ℕ) (α : ℝ) (hα : Int.fract α ≠ 0) :
    ‖eSum H α‖ ≤ FBound H α := by
  unfold FBound
  rw [if_neg hα]
  refine le_min (norm_eSum_le_card H α) ?_
  have hne : eChar α ≠ 1 := mt (eChar_eq_one_iff α).mp hα
  have hgeom : eSum H α = ((eChar α) ^ H - 1) / (eChar α - 1) := by
    unfold eSum
    simp_rw [eChar_nat_mul]
    exact geom_sum_eq hne H
  rw [hgeom, norm_div]
  have hnum : ‖(eChar α) ^ H - 1‖ ≤ 2 := by
    calc ‖(eChar α) ^ H - 1‖ ≤ ‖(eChar α) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_eChar, one_pow, norm_one]
      _ = 2 := by norm_num
  have hchar_eq : eChar α = eChar (Int.fract α) := by
    have h := Int.fract_add_floor α
    have hαeq : α = Int.fract α + (⌊α⌋ : ℝ) := by linarith
    conv_lhs => rw [hαeq]
    exact eChar_add_int _ _
  have hden_eq : ‖eChar α - 1‖ = 2 * Real.sin (Real.pi * Int.fract α) := by
    rw [hchar_eq]
    exact norm_eChar_sub_one (Int.fract α) (Int.fract_nonneg α) (Int.fract_lt_one α).le
  rw [hden_eq]
  have hf0 : 0 < Int.fract α := lt_of_le_of_ne (Int.fract_nonneg α) (Ne.symm hα)
  have hf1 : 0 < 1 - Int.fract α := by linarith [Int.fract_lt_one α]
  have hmin_pos : 0 < min (Int.fract α) (1 - Int.fract α) := lt_min hf0 hf1
  have hsin := two_mul_min_le_sin_pi (Int.fract α) (Int.fract_nonneg α) (Int.fract_lt_one α).le
  have hden_ge : 4 * min (Int.fract α) (1 - Int.fract α) ≤ 2 * Real.sin (Real.pi * Int.fract α) := by
    linarith
  calc ‖(eChar α) ^ H - 1‖ / (2 * Real.sin (Real.pi * Int.fract α))
      ≤ 2 / (2 * Real.sin (Real.pi * Int.fract α)) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ 2 / (4 * min (Int.fract α) (1 - Int.fract α)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    _ = 1 / (2 * min (Int.fract α) (1 - Int.fract α)) := by ring

lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 1 ≤ a) :
    (∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      if a = 1 then 2 else 1 / ((a - 1 : ℕ) : ℝ) := by
  have htele : ∀ c d : ℕ, 2 ≤ c →
      (∑ m ∈ Finset.Icc c d, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / ((c - 1 : ℕ) : ℝ) := by
    intro c d hc
    have hcomp : ∀ m ∈ Finset.Icc c d, (1 : ℝ) / (m : ℝ) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := hc.trans (Finset.mem_Icc.mp hm).1
      have ha' : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hb' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hdiff : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = m - 1 + 1)
        linarith
      rw [div_sub_div _ _ ha'.ne' hb'.ne', one_mul, mul_one, hdiff, sq]
      exact one_div_le_one_div_of_le (mul_pos ha' hb')
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m - 1 ≤ m)) hb'.le)
    refine (Finset.sum_le_sum hcomp).trans ?_
    by_cases hcd : c ≤ d
    · have hval : ∀ k : ℕ,
          (∑ m ∈ Finset.Icc c (c + k), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
            1 / ((c - 1 : ℕ) : ℝ) - 1 / ((c + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          have hIcc : Finset.Icc c (c + (j + 1)) = insert (c + (j + 1)) (Finset.Icc c (c + j)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih]
          have hsub : c + (j + 1) - 1 = c + j := by omega
          rw [hsub]; ring
      have hd_eq : d = c + (d - c) := by omega
      rw [hd_eq, hval (d - c)]
      have : 0 ≤ 1 / ((c + (d - c) : ℕ) : ℝ) := by positivity
      linarith
    · have hempty : Finset.Icc c d = ∅ := Finset.Icc_eq_empty hcd
      rw [hempty, Finset.sum_empty]
      positivity
  split_ifs with h1
  · subst h1
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 := htele 2 b (by omega)
      norm_num at h2 ⊢
      linarith
  · exact htele a b (by omega)

lemma sum_FBound_sq_le (H q : ℕ) (hH : 1 ≤ H) (hq : 1 ≤ q) :
    (∑ a ∈ Finset.range q, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) ≤ 4 * (q : ℝ) * (H : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  -- Split off a = 0 where FBound = 0
  have h0 : FBound H ((0 : ℝ) / (q : ℝ)) = 0 := by simp [FBound]
  have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, h0, zero_pow (by norm_num), zero_add]
  -- For 1 <= a < q, Int.fract (a/q) = a/q, and FBound(a/q) = FBound((q-a)/q)
  have hval : ∀ a ∈ Finset.Ico 1 q,
      FBound H ((a : ℝ) / (q : ℝ)) =
        min (H : ℝ) ((q : ℝ) / (2 * ((min a (q - a) : ℕ) : ℝ))) := by
    intro a ha
    have ⟨ha1, haq⟩ := Finset.mem_Ico.mp ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hlt1 : (a : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast haq)
    have hfr : Int.fract ((a : ℝ) / (q : ℝ)) = (a : ℝ) / (q : ℝ) :=
      Int.fract_eq_self.mpr ⟨by positivity, hlt1⟩
    unfold FBound
    rw [hfr, if_neg (div_ne_zero ha_pos.ne' hq_pos.ne')]
    congr 1
    have hsub : 1 - (a : ℝ) / (q : ℝ) = ((q - a : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub haq.le]; field_simp
    rw [hsub]
    have hmin : min ((a : ℝ) / (q : ℝ)) (((q - a : ℕ) : ℝ) / (q : ℝ)) =
        ((min a (q - a) : ℕ) : ℝ) / (q : ℝ) := by
      rcases le_total a (q - a) with h | h
      · rw [Nat.min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hq_pos.le)]
      · rw [Nat.min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hq_pos.le)]
    rw [hmin]
    have hmin_pos : (0 : ℝ) < ((min a (q - a) : ℕ) : ℝ) := by
      have : 0 < min a (q - a) := lt_min (by omega) (by omega)
      exact_mod_cast this
    field_simp
  -- Fold into 2 * sum over 1 <= a <= q / 2
  let half := q / 2
  have hfold : (∑ a ∈ Finset.Ico 1 q, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) ≤
      2 * ∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2 := by
    have hsub : Finset.Ico 1 q ⊆ Finset.Icc 1 half ∪ (Finset.Icc 1 half).image (fun a => q - a) := by
      intro a ha
      obtain ⟨ha1, haq⟩ := Finset.mem_Ico.mp ha
      by_cases hle : a ≤ half
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ha1, hle⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨q - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have h1 : (∑ a ∈ Finset.Ico 1 q, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) ≤
        (∑ a ∈ Finset.Icc 1 half, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) +
        (∑ a ∈ (Finset.Icc 1 half).image (fun a => q - a), (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) := by
      calc (∑ a ∈ Finset.Ico 1 q, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 half ∪ (Finset.Icc 1 half).image (fun a => q - a),
              (FBound H ((a : ℝ) / (q : ℝ))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := by
            have h := Finset.sum_union_inter (s₁ := Finset.Icc 1 half)
              (s₂ := (Finset.Icc 1 half).image (fun a => q - a))
              (f := fun a => (FBound H ((a : ℝ) / (q : ℝ))) ^ 2)
            have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 half ∩ (Finset.Icc 1 half).image (fun a => q - a),
                (FBound H ((a : ℝ) / (q : ℝ))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
    have hpart1 : (∑ a ∈ Finset.Icc 1 half, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) =
        ∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ⟨ha1, hah⟩ := Finset.mem_Icc.mp ha
      rw [hval a (Finset.mem_Ico.mpr ⟨ha1, by omega⟩)]
      have : min a (q - a) = a := Nat.min_eq_left (by omega)
      rw [this]
    have hpart2 : (∑ a ∈ (Finset.Icc 1 half).image (fun a => q - a), (FBound H ((a : ℝ) / (q : ℝ))) ^ 2) =
        ∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have ⟨ha1, hah⟩ := Finset.mem_Icc.mp ha
        rw [hval (q - a) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
        have : min (q - a) (q - (q - a)) = a := by
          rw [show q - (q - a) = a by omega]
          exact Nat.min_eq_right (by omega)
        rw [this]
      · intro a ha b hb hab
        have ⟨_, hah⟩ := Finset.mem_Icc.mp ha
        have ⟨_, hbh⟩ := Finset.mem_Icc.mp hb
        dsimp only at hab
        omega
    linarith
  refine hfold.trans ?_
  -- Now bound sum_{a=1}^{half} min(H, q/(2a))^2 <= 2 * q * H
  by_cases hqH : q ≤ H
  · have hsum_le : (∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) ≤
        ((q : ℝ) ^ 2 / 4) * (∑ a ∈ Finset.Icc 1 half, (1 : ℝ) / (a : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hle : min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) ≤ (q : ℝ) / (2 * (a : ℝ)) := min_le_right _ _
      have hnn : 0 ≤ min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) := le_min (by positivity) (by positivity)
      calc (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2
          ≤ ((q : ℝ) / (2 * (a : ℝ))) ^ 2 := by nlinarith
        _ = ((q : ℝ) ^ 2 / 4) * (1 / (a : ℝ) ^ 2) := by ring
    have hinv := sum_inv_sq_Icc_le 1 half le_rfl
    simp only [↓reduceIte] at hinv
    have hq_le_H : (q : ℝ) ≤ (H : ℝ) := by exact_mod_cast hqH
    nlinarith [mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 / 4)]
  · push Not at hqH
    set K := q / H
    have hK1 : 1 ≤ K := Nat.div_pos hqH.le hH
    have hK_le : (K : ℝ) * (H : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_mul_le_self q H
    have hq_lt : (q : ℝ) < ((K + 1 : ℕ) : ℝ) * (H : ℝ) := by
      have h1 : q < K * H + H := Nat.lt_div_mul_add (a := q) (b := H) (by omega)
      have h2 : q < (K + 1) * H := by nlinarith
      exact_mod_cast h2
    have hsplit : Finset.Icc 1 half ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) half := by
      intro a ha
      obtain ⟨ha1, hah⟩ := Finset.mem_Icc.mp ha
      by_cases hle : a ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨ha1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hah⟩)
    have hsum_split : (∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) ≤
        (∑ a ∈ Finset.Icc 1 K, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) +
        (∑ a ∈ Finset.Icc (K + 1) half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) := by
      calc (∑ a ∈ Finset.Icc 1 half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2)
          ≤ ∑ a ∈ Finset.Icc 1 K ∪ Finset.Icc (K + 1) half,
              (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := by
            have h := Finset.sum_union_inter (s₁ := Finset.Icc 1 K) (s₂ := Finset.Icc (K + 1) half)
              (f := fun a => (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2)
            have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 K ∩ Finset.Icc (K + 1) half,
                (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
    have hpart1 : (∑ a ∈ Finset.Icc 1 K, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) ≤
        (q : ℝ) * (H : ℝ) := by
      calc (∑ a ∈ Finset.Icc 1 K, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2)
          ≤ ∑ _a ∈ Finset.Icc 1 K, (H : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hle : min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) ≤ (H : ℝ) := min_le_left _ _
            have hnn : 0 ≤ min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) := le_min (by positivity) (by positivity)
            nlinarith
        _ = (K : ℝ) * (H : ℝ) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]
        _ ≤ (q : ℝ) * (H : ℝ) := by nlinarith
    have hpart2 : (∑ a ∈ Finset.Icc (K + 1) half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) ≤
        (q : ℝ) * (H : ℝ) := by
      have hle1 : (∑ a ∈ Finset.Icc (K + 1) half, (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2) ≤
          ((q : ℝ) ^ 2 / 4) * (∑ a ∈ Finset.Icc (K + 1) half, (1 : ℝ) / (a : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have hle : min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) ≤ (q : ℝ) / (2 * (a : ℝ)) := min_le_right _ _
        have hnn : 0 ≤ min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ))) := le_min (by positivity) (by positivity)
        calc (min (H : ℝ) ((q : ℝ) / (2 * (a : ℝ)))) ^ 2
            ≤ ((q : ℝ) / (2 * (a : ℝ))) ^ 2 := by nlinarith
          _ = ((q : ℝ) ^ 2 / 4) * (1 / (a : ℝ) ^ 2) := by ring
      have hinv := sum_inv_sq_Icc_le (K + 1) half (by omega)
      rw [if_neg (by omega), show K + 1 - 1 = K by omega] at hinv
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have h2K : (q : ℝ) ≤ 2 * (K : ℝ) * (H : ℝ) := by
        have h1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
        nlinarith
      have hdiv : (q : ℝ) ^ 2 / 4 * (1 / (K : ℝ)) ≤ (q : ℝ) * (H : ℝ) := by
        rw [show (q : ℝ) ^ 2 / 4 * (1 / (K : ℝ)) = (q : ℝ) ^ 2 / (4 * (K : ℝ)) by ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact hle1.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans hdiv)
    linarith

/-! ### Piece 4B & 4C: Prime-indexed Box, CRT bijection, and Montgomery-Vaughan Lemma 1 -/

section PrimeIndexed

variable {P0 : Finset ℕ}

def Box (U : Finset P0) : Finset (P0 → ℕ) :=
  Fintype.piFinset fun p : P0 => if p ∈ U then Finset.range p.val else {0}

noncomputable def angle (u : P0 → ℕ) : ℝ :=
  ∑ p : P0, (u p : ℝ) / (p.val : ℝ)

lemma card_Box (U : Finset P0) : (Box U).card = ∏ p ∈ U, p.val := by
  unfold Box
  rw [Fintype.card_piFinset]
  have h1 : ∀ p : P0, (if p ∈ U then Finset.range p.val else ({0} : Finset ℕ)).card =
      if p ∈ U then p.val else 1 := by
    intro p; split_ifs <;> simp
  simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]

lemma crt_angle_bijection (hP0 : ∀ p ∈ P0, p.Prime) (U : Finset P0) :
    ∃ f : (P0 → ℕ) → ℕ,
      Set.BijOn f (Box U : Set (P0 → ℕ)) (Finset.range (∏ p ∈ U, p.val) : Set ℕ) ∧
      ∀ u ∈ Box U, ∃ z : ℤ, angle u = ((f u : ℝ) / ((∏ p ∈ U, p.val : ℕ) : ℝ)) + (z : ℝ) := by
  set q := ∏ p ∈ U, p.val
  have hq_pos : 0 < q := Finset.prod_pos fun p _ => (hP0 p.val p.property).pos
  let f : (P0 → ℕ) → ℕ := fun u => (∑ p ∈ U, u p * (q / p.val)) % q
  refine ⟨f, ?_, ?_⟩
  · -- BijOn via mapsTo + injOn + card equality
    have hmaps : Set.MapsTo f (Box U : Set (P0 → ℕ)) (Finset.range q : Set ℕ) := by
      intro u _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hq_pos))
    have hinj : Set.InjOn f (Box U : Set (P0 → ℕ)) := by
      intro u hu v hv huv
      have hu' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hu)
      have hv' := Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv)
      funext p
      by_cases hpU : p ∈ U
      · have hup : u p < p.val := Finset.mem_range.mp (by simpa [hpU] using hu' p)
        have hvp : v p < p.val := Finset.mem_range.mp (by simpa [hpU] using hv' p)
        have hprime : p.val.Prime := hP0 p.val p.property
        have hpdvdq : p.val ∣ q := Finset.dvd_prod_of_mem _ hpU
        -- Since sum u_r (q/r) == sum v_r (q/r) mod q, also mod p!
        have hmodp : (∑ r ∈ U, u r * (q / r.val)) % p.val = (∑ r ∈ U, v r * (q / r.val)) % p.val := by
          have h1 : ∀ n, (n % q) % p.val = n % p.val := fun n => Nat.mod_mod_of_dvd n hpdvdq
          rw [← h1 (∑ r ∈ U, u r * (q / r.val)), ← h1 (∑ r ∈ U, v r * (q / r.val))]
          exact congrArg (· % p.val) huv
        -- For r in U, r != p, p | (q / r)
        have hdiv_other : ∀ r ∈ U.erase p, p.val ∣ (q / r.val) := by
          intro r hr
          obtain ⟨hne, hrU⟩ := Finset.mem_erase.mp hr
          have hqeq : q = r.val * ∏ s ∈ U.erase r, s.val := (Finset.mul_prod_erase U _ hrU).symm
          have hr_pos : 0 < r.val := (hP0 r.val r.property).pos
          rw [hqeq, Nat.mul_div_cancel_left _ hr_pos]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hpU⟩)
        have hsum_mod : ∀ w : P0 → ℕ,
            (∑ r ∈ U, w r * (q / r.val)) % p.val = (w p * (q / p.val)) % p.val := by
          intro w
          rw [← Finset.add_sum_erase U _ hpU, Nat.add_mod]
          have hzero : (∑ r ∈ U.erase p, w r * (q / r.val)) % p.val = 0 :=
            Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun r hr => dvd_mul_of_dvd_right (hdiv_other r hr) _)
          rw [hzero, add_zero, Nat.mod_mod]
        rw [hsum_mod u, hsum_mod v] at hmodp
        -- Coprimality of p and q / p
        have hcop : Nat.Coprime p.val (q / p.val) := by
          have hqeq : q = p.val * ∏ s ∈ U.erase p, s.val := (Finset.mul_prod_erase U _ hpU).symm
          rw [hqeq, Nat.mul_div_cancel_left _ hprime.pos]
          refine Nat.Coprime.prod_right fun s hs => ?_
          obtain ⟨hne, _⟩ := Finset.mem_erase.mp hs
          exact (Nat.coprime_primes hprime (hP0 s.val s.property)).mpr
            (fun h => hne (Subtype.ext h.symm))
        -- Conclude u p = v p
        have heq_z : ((u p : ℤ) - (v p : ℤ)) * ((q / p.val : ℕ) : ℤ) ≡ 0 [ZMOD p.val] := by
          rw [Int.ModEq, Int.zero_emod]
          have : ((u p * (q / p.val) : ℕ) : ℤ) ≡ ((v p * (q / p.val) : ℕ) : ℤ) [ZMOD p.val] := by
            rw [Int.ModEq]; exact_mod_cast hmodp
          have hdvd := Int.ModEq.dvd this.symm
          push_cast at hdvd
          have : (u p : ℤ) * ↑(q / p.val) - (v p : ℤ) * ↑(q / p.val) = ((u p : ℤ) - (v p : ℤ)) * ↑(q / p.val) := by ring
          rw [← this]
          exact Int.emod_eq_zero_of_dvd hdvd
        have hdvd_mul : (p.val : ℤ) ∣ ((u p : ℤ) - (v p : ℤ)) * ((q / p.val : ℕ) : ℤ) :=
          Int.dvd_of_emod_eq_zero heq_z
        have hdvd_diff : (p.val : ℤ) ∣ ((u p : ℤ) - (v p : ℤ)) :=
          (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop)).dvd_of_dvd_mul_right hdvd_mul
        have hmod_uv : u p % p.val = v p % p.val := by
          have := Int.modEq_iff_dvd.mpr hdvd_diff
          have : ((u p : ℤ) % (p.val : ℤ)) = ((v p : ℤ) % (p.val : ℤ)) := this.symm
          exact_mod_cast this
        rwa [Nat.mod_eq_of_lt hup, Nat.mod_eq_of_lt hvp] at hmod_uv
      · have hup : u p = 0 := Finset.mem_singleton.mp (by simpa [hpU] using hu' p)
        have hvp : v p = 0 := Finset.mem_singleton.mp (by simpa [hpU] using hv' p)
        rw [hup, hvp]
    have hcard : (Box U).card = (Finset.range q).card := by rw [card_Box, Finset.card_range]
    have hsurj : Set.SurjOn f (Box U : Set (P0 → ℕ)) (Finset.range q : Set ℕ) := by
      have himg_sub : (Box U).image f ⊆ Finset.range q := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hu))
      have himg_card : ((Box U).image f).card = (Finset.range q).card := by
        rw [Finset.card_image_of_injOn hinj, hcard]
      have himg_eq : (Box U).image f = Finset.range q :=
        Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
      intro y hy
      have hy' : y ∈ (Box U).image f := himg_eq.symm ▸ Finset.mem_coe.mp hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨u, Finset.mem_coe.mpr hu, rfl⟩
    exact ⟨hmaps, hinj, hsurj⟩
  · intro u hu
    have hu' := Fintype.mem_piFinset.mp hu
    have hangle : angle u = ((∑ p ∈ U, u p * (q / p.val) : ℕ) : ℝ) / (q : ℝ) := by
      unfold angle
      have hzero : ∀ p : P0, p ∉ U → (u p : ℝ) / (p.val : ℝ) = 0 := by
        intro p hpU
        have : u p = 0 := Finset.mem_singleton.mp (by simpa [hpU] using hu' p)
        simp [this]
      rw [← Finset.sum_subset (Finset.subset_univ U) (fun p _ hp => hzero p hp)]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hpU => ?_
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).pos
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hdvd : p.val ∣ q := Finset.dvd_prod_of_mem _ hpU
      have hcast : ((q / p.val : ℕ) : ℝ) = (q : ℝ) / (p.val : ℝ) := by
        rw [Nat.cast_div hdvd hp_pos.ne']
      rw [hcast]
      field_simp
    rw [hangle]
    set S := ∑ p ∈ U, u p * (q / p.val)
    refine ⟨((S / q : ℕ) : ℤ), ?_⟩
    have hdivmod : (S : ℝ) = (f u : ℝ) + (q : ℝ) * ((S / q : ℕ) : ℝ) := by
      have : S = S % q + q * (S / q) := by linarith [Nat.div_add_mod S q]
      exact_mod_cast this
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    rw [hdivmod]
    simp only [Int.cast_natCast]
    field_simp

lemma sum_Box_FBound_sq_le (hP0 : ∀ p ∈ P0, p.Prime) (U : Finset P0) (H : ℕ) (hH : 1 ≤ H) :
    (∑ u ∈ Box U, (FBound H (angle u)) ^ 2) ≤ 4 * ((∏ p ∈ U, p.val : ℕ) : ℝ) * (H : ℝ) := by
  obtain ⟨f, hbij, hper⟩ := crt_angle_bijection hP0 U
  set q := ∏ p ∈ U, p.val
  have hq1 : 1 ≤ q := Finset.prod_pos fun (p : P0) _ => (hP0 p.val p.property).pos
  have heq : (∑ u ∈ Box U, (FBound H (angle u)) ^ 2) =
      ∑ a ∈ Finset.range q, (FBound H ((a : ℝ) / (q : ℝ))) ^ 2 := by
    refine Finset.sum_bij (fun u _ => f u) ?_ ?_ ?_ ?_
    · intro u hu; exact Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hu))
    · intro u₁ hu₁ u₂ hu₂ h; exact hbij.injOn (Finset.mem_coe.mpr hu₁) (Finset.mem_coe.mpr hu₂) h
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr ha)
      exact ⟨u, Finset.mem_coe.mp hu, rfl⟩
    · intro u hu
      rw [FBound_periodic H (hper u hu)]
  rw [heq]
  exact sum_FBound_sq_le H q hH hq1

lemma angle_fract_ne_zero_of_nz (hP0 : ∀ p ∈ P0, p.Prime) {U : Finset P0} (hU : U.Nonempty)
    {u : P0 → ℕ} (hu : ∀ p : P0, p ∈ U → 1 ≤ u p ∧ u p < p.val)
    (hu0 : ∀ p : P0, p ∉ U → u p = 0) :
    Int.fract (angle u) ≠ 0 := by
  obtain ⟨p, hpU⟩ := hU
  set q := ∏ r ∈ U, r.val
  have hq_pos : 0 < q := Finset.prod_pos fun r _ => (hP0 r.val r.property).pos
  have hprime : p.val.Prime := hP0 p.val p.property
  have hangle : angle u = ((∑ r ∈ U, u r * (q / r.val) : ℕ) : ℝ) / (q : ℝ) := by
    unfold angle
    rw [← Finset.sum_subset (Finset.subset_univ U) (fun r _ hr => by simp [hu0 r hr])]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hrU => ?_
    have hr_pos : (0 : ℝ) < (r.val : ℝ) := by exact_mod_cast (hP0 r.val r.property).pos
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hdvd : r.val ∣ q := Finset.dvd_prod_of_mem _ hrU
    rw [Nat.cast_div hdvd hr_pos.ne']
    field_simp
  intro hfr
  have hint : ∃ z : ℤ, angle u = (z : ℝ) := ⟨⌊angle u⌋, by linarith [Int.fract_add_floor (angle u)]⟩
  obtain ⟨z, hz⟩ := hint
  rw [hangle] at hz
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  have hmul : ((∑ r ∈ U, u r * (q / r.val) : ℕ) : ℝ) = (z : ℝ) * (q : ℝ) := by
    rwa [div_eq_iff hq_ne] at hz
  have hmul_z : ((∑ r ∈ U, u r * (q / r.val) : ℕ) : ℤ) = z * (q : ℤ) := by
    have h1 : (((∑ r ∈ U, u r * (q / r.val) : ℕ) : ℤ) : ℝ) = ((z * (q : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast]; exact hmul
    exact Int.cast_injective h1
  have hqdvd : q ∣ ∑ r ∈ U, u r * (q / r.val) := by
    have : (q : ℤ) ∣ ((∑ r ∈ U, u r * (q / r.val) : ℕ) : ℤ) := ⟨z, by linarith⟩
    exact Int.natCast_dvd_natCast.mp this
  have hpdvd_sum : p.val ∣ ∑ r ∈ U, u r * (q / r.val) :=
    (Finset.dvd_prod_of_mem _ hpU).trans hqdvd
  have hdiv_other : ∀ r ∈ U.erase p, p.val ∣ (q / r.val) := by
    intro r hr
    obtain ⟨hne, hrU⟩ := Finset.mem_erase.mp hr
    have hqeq : q = r.val * ∏ s ∈ U.erase r, s.val := (Finset.mul_prod_erase U _ hrU).symm
    rw [hqeq, Nat.mul_div_cancel_left _ (hP0 r.val r.property).pos]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hpU⟩)
  rw [← Finset.add_sum_erase U _ hpU] at hpdvd_sum
  have hpdvd_term : p.val ∣ u p * (q / p.val) := by
    have hrest : p.val ∣ ∑ r ∈ U.erase p, u r * (q / r.val) :=
      Finset.dvd_sum fun r hr => dvd_mul_of_dvd_right (hdiv_other r hr) _
    exact (Nat.dvd_add_left hrest).mp hpdvd_sum
  have hcop : Nat.Coprime p.val (q / p.val) := by
    have hqeq : q = p.val * ∏ s ∈ U.erase p, s.val := (Finset.mul_prod_erase U _ hpU).symm
    rw [hqeq, Nat.mul_div_cancel_left _ hprime.pos]
    refine Nat.Coprime.prod_right fun s hs => ?_
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hs
    exact (Nat.coprime_primes hprime (hP0 s.val s.property)).mpr (fun h => hne (Subtype.ext h.symm))
  have hpdvd_u : p.val ∣ u p := hcop.dvd_of_dvd_mul_right hpdvd_term
  obtain ⟨h1, h2⟩ := hu p hpU
  exact absurd (Nat.le_of_dvd (by omega) hpdvd_u) (by omega)

/-! ### Piece 4C: Single-prime Cauchy-Schwarz and Montgomery-Vaughan Lemma 1 -/

lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h1 : 0 ≤ ∑ i ∈ s, (f i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ s, (g i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  exact Real.le_sqrt_of_sq_le hsq

lemma single_prime_cs {r p : ℕ} (hp : 0 < p) (J : Finset (Fin r)) (hJ : 2 ≤ J.card)
    (f : Fin r → ℕ → ℝ) (hf : ∀ i a, 0 ≤ f i a) :
    let V := (Fintype.piFinset fun i : Fin r => if i ∈ J then Finset.range p else {0}).filter
      (fun v => p ∣ ∑ i : Fin r, v i)
    (∑ v ∈ V, ∏ i ∈ J, f i (v i)) ≤
      (1 / (p : ℝ)) * ∏ i ∈ J, Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2) := by
  intro V
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  let J' := (J.erase i1).erase i2
  have hJ_split : J = insert i1 (insert i2 J') := by
    ext i
    simp only [J', Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hi; by_cases h1 : i = i1
      · left; exact h1
      · by_cases h2 : i = i2
        · right; left; exact h2
        · right; right; exact ⟨h2, h1, hi⟩
    · rintro (rfl | rfl | ⟨_, _, hi⟩) <;> assumption
  have hi1_nmem : i1 ∉ insert i2 J' := by simp [J', hne]
  have hi2_nmem : i2 ∉ J' := by simp [J']
  let W := Fintype.piFinset fun i : Fin r => if i ∈ J' then Finset.range p else {0}
  -- Bijection between V and W x range p: given (w, a), set v i1 = a, v i2 = (p - (a + sum w) % p) % p
  let mkV (w : Fin r → ℕ) (a : ℕ) : Fin r → ℕ :=
    Function.update (Function.update w i1 a) i2 ((p - (a + ∑ i ∈ J', w i) % p) % p)
  have hsum_V : (∑ v ∈ V, ∏ i ∈ J, f i (v i)) =
      ∑ w ∈ W, (∏ i ∈ J', f i (w i)) *
        ∑ a ∈ Finset.range p, f i1 a * f i2 ((p - (a + ∑ i ∈ J', w i) % p) % p) := by
    have hprod_rhs : (∑ w ∈ W, (∏ i ∈ J', f i (w i)) *
        ∑ a ∈ Finset.range p, f i1 a * f i2 ((p - (a + ∑ i ∈ J', w i) % p) % p)) =
        ∑ x ∈ W ×ˢ Finset.range p,
          (∏ i ∈ J', f i (x.1 i)) * (f i1 x.2 * f i2 ((p - (x.2 + ∑ i ∈ J', x.1 i) % p) % p)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
    rw [hprod_rhs]
    symm
    refine Finset.sum_bij (fun x _ => mkV x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨w, a⟩ hx
      obtain ⟨hw, ha⟩ := Finset.mem_product.mp hx
      have hw' := Fintype.mem_piFinset.mp hw
      have ha' := Finset.mem_range.mp ha
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · unfold mkV
        by_cases h2 : i = i2
        · subst h2; simp [hi2, Nat.mod_lt _ hp]
        · rw [Function.update_of_ne h2]
          by_cases h1 : i = i1
          · subst h1; simp [hi1, ha']
          · rw [Function.update_of_ne h1]
            have hiJ : i ∈ J ↔ i ∈ J' := by simp [J', h1, h2]
            simpa [hiJ] using hw' i
      · -- Show p | sum_i mkV w a i
        have hsum_eq : (∑ i : Fin r, mkV w a i) =
            a + ((p - (a + ∑ i ∈ J', w i) % p) % p) + ∑ i ∈ J', w i := by
          have hzero : ∀ i : Fin r, i ∉ J → mkV w a i = 0 := by
            intro i hi
            have h1 : i ≠ i1 := fun h => hi (h ▸ hi1)
            have h2 : i ≠ i2 := fun h => hi (h ▸ hi2)
            have hiJ' : i ∉ J' := fun h => hi (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
            unfold mkV
            rw [Function.update_of_ne h2, Function.update_of_ne h1]
            exact Finset.mem_singleton.mp (by simpa [hiJ'] using hw' i)
          rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => hzero i hi),
              hJ_split, Finset.sum_insert hi1_nmem, Finset.sum_insert hi2_nmem]
          have hm1 : mkV w a i1 = a := by unfold mkV; rw [Function.update_of_ne hne, Function.update_self]
          have hm2 : mkV w a i2 = (p - (a + ∑ i ∈ J', w i) % p) % p := by unfold mkV; rw [Function.update_self]
          have hmJ' : ∑ i ∈ J', mkV w a i = ∑ i ∈ J', w i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have h2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
            have h1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            unfold mkV; rw [Function.update_of_ne h2, Function.update_of_ne h1]
          rw [hm1, hm2, hmJ']; ring
        rw [hsum_eq]
        set S := a + ∑ i ∈ J', w i
        have hre : a + (p - S % p) % p + ∑ i ∈ J', w i = S + (p - S % p) % p := by omega
        rw [hre]
        refine Nat.dvd_of_mod_eq_zero ?_
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases hm0 : S % p = 0
        · simp [hm0]
        · have hlt : S % p < p := Nat.mod_lt S hp
          have hsub : (p - S % p) % p = p - S % p := Nat.mod_eq_of_lt (by omega)
          rw [hsub, show S % p + (p - S % p) = p by omega, Nat.mod_self]
    · rintro ⟨w₁, a₁⟩ hx₁ ⟨w₂, a₂⟩ hx₂ heq
      obtain ⟨hw₁, _⟩ := Finset.mem_product.mp hx₁
      obtain ⟨hw₂, _⟩ := Finset.mem_product.mp hx₂
      have hw₁' := Fintype.mem_piFinset.mp hw₁
      have hw₂' := Fintype.mem_piFinset.mp hw₂
      have ha : a₁ = a₂ := by
        have := congrFun heq i1
        unfold mkV at this
        simpa [Function.update_of_ne hne] using this
      have hw : w₁ = w₂ := by
        funext i
        by_cases hi : i ∈ J'
        · have h2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
          have h1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have := congrFun heq i
          unfold mkV at this
          rwa [Function.update_of_ne h2, Function.update_of_ne h1,
               Function.update_of_ne h2, Function.update_of_ne h1] at this
        · have h1 := Finset.mem_singleton.mp (by simpa [hi] using hw₁' i)
          have h2 := Finset.mem_singleton.mp (by simpa [hi] using hw₂' i)
          rw [h1, h2]
      exact Prod.ext hw ha
    · intro v hv
      obtain ⟨hvbox, hpdvd⟩ := Finset.mem_filter.mp hv
      have hv' := Fintype.mem_piFinset.mp hvbox
      let w : Fin r → ℕ := fun i => if i ∈ J' then v i else 0
      refine ⟨(w, v i1), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩, ?_⟩
      · by_cases hi : i ∈ J'
        · have hiJ : i ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
          simpa [w, hi, hiJ] using hv' i
        · simp [w, hi]
      · simpa [hi1] using hv' i1
      · funext i
        unfold mkV
        by_cases h2 : i = i2
        · rw [h2, Function.update_self]
          have hv2_lt : v i2 < p := Finset.mem_range.mp (by simpa [hi2] using hv' i2)
          have hsum_v : (∑ j : Fin r, v j) = v i1 + v i2 + ∑ j ∈ J', w j := by
            have hzero : ∀ j : Fin r, j ∉ J → v j = 0 := fun j hj =>
              Finset.mem_singleton.mp (by simpa [hj] using hv' j)
            rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => hzero j hj),
                hJ_split, Finset.sum_insert hi1_nmem, Finset.sum_insert hi2_nmem]
            have hJ'eq : ∑ j ∈ J', v j = ∑ j ∈ J', w j :=
              Finset.sum_congr rfl fun j hj => by simp [w, hj]
            rw [hJ'eq]; ring
          rw [hsum_v] at hpdvd
          set S := v i1 + ∑ j ∈ J', w j
          have hmod0 : (S + v i2) % p = 0 := Nat.mod_eq_zero_of_dvd (by rwa [show S + v i2 = v i1 + v i2 + ∑ j ∈ J', w j by omega])
          by_cases hm0 : S % p = 0
          · have : v i2 % p = 0 := by rw [Nat.add_mod, hm0, zero_add, Nat.mod_mod] at hmod0; exact hmod0
            rw [Nat.mod_eq_of_lt hv2_lt] at this
            simp [hm0, this]
          · have hlt : S % p < p := Nat.mod_lt S hp
            have h1 : (S % p + v i2) % p = 0 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hv2_lt] at hmod0; exact hmod0
            have h2' : S % p + v i2 = p := by
              obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
              have hk1 : k = 1 := by
                rcases k with _ | _ | k
                · omega
                · rfl
                · nlinarith
              rw [hk1, mul_one] at hk; exact hk
            rw [show p - S % p = v i2 by omega, Nat.mod_eq_of_lt hv2_lt]
        · rw [Function.update_of_ne h2]
          by_cases h1 : i = i1
          · rcases h1 with rfl; rw [Function.update_self]
          · rw [Function.update_of_ne h1]
            by_cases hi : i ∈ J'
            · simp [w, hi]
            · have hiJ : i ∉ J := fun h => hi (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, h⟩⟩)
              simp [w, hi, Finset.mem_singleton.mp (by simpa [hiJ] using hv' i)]
    · rintro ⟨w, a⟩ hx
      rw [hJ_split, Finset.prod_insert hi1_nmem, Finset.prod_insert hi2_nmem]
      have hm1 : mkV w a i1 = a := by unfold mkV; rw [Function.update_of_ne hne, Function.update_self]
      have hm2 : mkV w a i2 = (p - (a + ∑ i ∈ J', w i) % p) % p := by unfold mkV; rw [Function.update_self]
      have hmJ' : ∏ i ∈ J', f i (mkV w a i) = ∏ i ∈ J', f i (w i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have h2 : i ≠ i2 := (Finset.mem_erase.mp hi).1
        have h1 : i ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        unfold mkV; rw [Function.update_of_ne h2, Function.update_of_ne h1]
      rw [hm1, hm2, hmJ']; ring
  rw [hsum_V]
  -- Bound the inner sum over a via Cauchy-Schwarz!
  have hmod_inv : ∀ (shift a : ℕ), a < p →
      (p - ((p - (a + shift) % p) % p + shift) % p) % p = a := by
    intro shift a ha
    set s := (a + shift) % p
    have hs : s < p := Nat.mod_lt _ hp
    set b := (p - s) % p
    have hb : b < p := Nat.mod_lt _ hp
    have hsb : (b + s) % p = 0 := by
      by_cases hs0 : s = 0
      · simp [b, hs0]
      · have hbe : b = p - s := Nat.mod_eq_of_lt (by omega)
        rw [hbe, show p - s + s = p by omega, Nat.mod_self]
    have hmod_ab : (b + shift + a) % p = 0 := by
      have h1 : (b + (a + shift)) % p = (b + s) % p := by
        rw [Nat.add_mod, Nat.add_mod b s, show (a + shift) % p = s by rfl, Nat.mod_eq_of_lt hs]
      rwa [show b + shift + a = b + (a + shift) by omega, h1]
    set t := (b + shift) % p
    have ht : t < p := Nat.mod_lt _ hp
    have hta : (t + a) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod_ab
    by_cases ht0 : t = 0
    · have ha0 : a = 0 := by
        rw [ht0, zero_add, Nat.mod_eq_of_lt ha] at hta; exact hta
      simp [ht0, ha0]
    · have hsum : t + a = p := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hta
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · nlinarith
        rw [hk1, mul_one] at hk; exact hk
      rw [show p - t = a by omega, Nat.mod_eq_of_lt ha]
  have hinner : ∀ w : Fin r → ℕ,
      (∑ a ∈ Finset.range p, f i1 a * f i2 ((p - (a + ∑ i ∈ J', w i) % p) % p)) ≤
        Real.sqrt (∑ a ∈ Finset.range p, (f i1 a) ^ 2) *
        Real.sqrt (∑ a ∈ Finset.range p, (f i2 a) ^ 2) := by
    intro w
    set shift := ∑ i ∈ J', w i
    let g (a : ℕ) : ℝ := f i2 ((p - (a + shift) % p) % p)
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.range p) (f i1) g
    have hperm : (∑ a ∈ Finset.range p, (g a) ^ 2) = ∑ a ∈ Finset.range p, (f i2 a) ^ 2 := by
      refine Finset.sum_bij (fun a _ => (p - (a + shift) % p) % p) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := hmod_inv shift a₁ (Finset.mem_range.mp ha₁)
        have h2 := hmod_inv shift a₂ (Finset.mem_range.mp ha₂)
        rw [heq] at h1; linarith
      · intro b hb
        refine ⟨(p - (b + shift) % p) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp),
          hmod_inv shift b (Finset.mem_range.mp hb)⟩
      · intro _ _; rfl
    rwa [hperm] at hcs
  have hsum_W_le :
      (∑ w ∈ W, (∏ i ∈ J', f i (w i)) *
        ∑ a ∈ Finset.range p, f i1 a * f i2 ((p - (a + ∑ i ∈ J', w i) % p) % p)) ≤
      (∑ w ∈ W, ∏ i ∈ J', f i (w i)) *
        (Real.sqrt (∑ a ∈ Finset.range p, (f i1 a) ^ 2) *
         Real.sqrt (∑ a ∈ Finset.range p, (f i2 a) ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hinner w) (Finset.prod_nonneg fun i _ => hf i _)
  have hsum_W_prod : (∑ w ∈ W, ∏ i ∈ J', f i (w i)) =
      ∏ i ∈ J', ∑ a ∈ Finset.range p, f i a := by
    have h1 : (∑ w ∈ W, ∏ i ∈ J', f i (w i)) =
        ∑ w ∈ W, ∏ i : Fin r, (if i ∈ J' then f i (w i) else 1) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1]
    have h3 : (∏ i : Fin r, ∑ a ∈ (if i ∈ J' then Finset.range p else {0}),
        (if i ∈ J' then f i a else 1)) =
        ∑ w ∈ W, ∏ i : Fin r, (if i ∈ J' then f i (w i) else 1) := by
      simpa [W] using (Finset.prod_univ_sum (t := fun i : Fin r => if i ∈ J' then Finset.range p else {0})
        (f := fun i a => if i ∈ J' then f i a else 1))
    rw [← h3]
    have h4 : ∀ i : Fin r,
        (∑ a ∈ (if i ∈ J' then Finset.range p else ({0} : Finset ℕ)), (if i ∈ J' then f i a else 1)) =
        if i ∈ J' then ∑ a ∈ Finset.range p, f i a else 1 := by
      intro i; by_cases hi : i ∈ J' <;> simp [hi]
    simp_rw [h4, Finset.prod_ite_mem, Finset.univ_inter]
  have hlin_cs : ∀ i ∈ J',
      (∑ a ∈ Finset.range p, f i a) ≤ Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2) := by
    intro i _
    have hcs := sum_mul_le_sqrt_mul_sqrt (Finset.range p) (fun _ => (1 : ℝ)) (f i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    rwa [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (p : ℝ))] at hcs
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hprod_J' : (∏ i ∈ J', ∑ a ∈ Finset.range p, f i a) ≤
      ∏ i ∈ J', Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2) :=
    Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun a _ => hf i a) hlin_cs
  have hrhs_eq :
      (∏ i ∈ J', Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2)) *
        (Real.sqrt (∑ a ∈ Finset.range p, (f i1 a) ^ 2) *
         Real.sqrt (∑ a ∈ Finset.range p, (f i2 a) ^ 2)) =
      (1 / (p : ℝ)) * ∏ i ∈ J, Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2) := by
    rw [hJ_split, Finset.prod_insert hi1_nmem, Finset.prod_insert hi2_nmem]
    rw [Real.sqrt_mul hp_pos_r.le, Real.sqrt_mul hp_pos_r.le]
    have hsqp : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos_r.le
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos_r.ne'
    calc (∏ i ∈ J', Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2)) *
          (Real.sqrt (∑ a ∈ Finset.range p, (f i1 a) ^ 2) *
           Real.sqrt (∑ a ∈ Finset.range p, (f i2 a) ^ 2))
        = (1 / (p : ℝ)) * ((Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) *
          ((Real.sqrt (∑ a ∈ Finset.range p, (f i1 a) ^ 2) *
            Real.sqrt (∑ a ∈ Finset.range p, (f i2 a) ^ 2)) *
           ∏ i ∈ J', Real.sqrt ((p : ℝ) * ∑ a ∈ Finset.range p, (f i a) ^ 2))) := by
          rw [hsqp]; field_simp
      _ = _ := by ring
  refine hsum_W_le.trans ?_
  rw [hsum_W_prod, ← hrhs_eq]
  exact mul_le_mul_of_nonneg_right hprod_J' (by positivity)

/-! ### Montgomery-Vaughan Lemma 1 in prime-indexed Box coordinates -/

def JointBox {r : ℕ} (S : Fin r → Finset P0) : Finset (Fin r → P0 → ℕ) :=
  Fintype.piFinset fun i => Box (S i)

def ZeroSum {r : ℕ} (P : Finset P0) (S : Fin r → Finset P0) : Finset (Fin r → P0 → ℕ) :=
  (JointBox S).filter fun c => ∀ p ∈ P, p.val ∣ ∑ i : Fin r, c i p

lemma mv_lemma1 {r : ℕ} (hP0 : ∀ p ∈ P0, p.Prime) :
    ∀ (P : Finset P0) (S : Fin r → Finset P0) (G : Fin r → (P0 → ℕ) → ℝ),
      (∀ i, S i ⊆ P) →
      (∀ p ∈ P, 2 ≤ (Finset.univ.filter fun i : Fin r => p ∈ S i).card) →
      (∀ i u, 0 ≤ G i u) →
      (∑ c ∈ ZeroSum P S, ∏ i : Fin r, G i (c i)) ≤
        (1 / ((∏ p ∈ P, p.val : ℕ) : ℝ)) *
        ∏ i : Fin r, Real.sqrt (((∏ p ∈ S i, p.val : ℕ) : ℝ) * ∑ u ∈ Box (S i), (G i u) ^ 2) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro S G hS _ hG
    have hSe : ∀ i, S i = ∅ := fun i => Finset.subset_empty.mp (hS i)
    have hBox0 : ∀ i, Box (S i) = {fun _ => 0} := by
      intro i; ext u
      simp only [Box, hSe i, Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset,
        Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h p => congrFun h p⟩
    have hZS : ZeroSum (∅ : Finset P0) S = {fun _ _ => 0} := by
      ext c
      simp only [ZeroSum, JointBox, Finset.mem_filter, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true, Fintype.mem_piFinset, hBox0, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [hZS, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one, div_one, one_mul]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [hBox0 i, hSe i, Finset.prod_empty, Nat.cast_one, one_mul, Finset.sum_singleton,
        Real.sqrt_sq (hG i _)]
  | insert p P' hpP' ih =>
    intro S G hS hdeg hG
    let S' : Fin r → Finset P0 := fun i => (S i).erase p
    let J : Finset (Fin r) := Finset.univ.filter fun i => p ∈ S i
    have hJ2 : 2 ≤ J.card := hdeg p (Finset.mem_insert_self p P')
    have hS'_sub : ∀ i, S' i ⊆ P' := fun i q hq => by
      obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
      exact (Finset.mem_insert.mp (hS i hqS)).resolve_left hne
    have hdeg' : ∀ q ∈ P', 2 ≤ (Finset.univ.filter fun i : Fin r => q ∈ S' i).card := by
      intro q hq
      have hqp : q ≠ p := fun h => hpP' (h ▸ hq)
      have heq : (Finset.univ.filter fun i : Fin r => q ∈ S' i) =
          (Finset.univ.filter fun i : Fin r => q ∈ S i) := by
        ext i; simp [S', hqp]
      rw [heq]
      exact hdeg q (Finset.mem_insert_of_mem hq)
    have hp_pos : 0 < p.val := (hP0 p.val p.property).pos
    let V := (Fintype.piFinset fun i : Fin r => if i ∈ J then Finset.range p.val else {0}).filter
      (fun v => p.val ∣ ∑ i : Fin r, v i)
    -- Bijection between ZeroSum (insert p P') S and ZeroSum P' S' x V
    let merge (c' : Fin r → P0 → ℕ) (v : Fin r → ℕ) : Fin r → P0 → ℕ :=
      fun i => Function.update (c' i) p (v i)
    have hsplit_sum : (∑ c ∈ ZeroSum (insert p P') S, ∏ i : Fin r, G i (c i)) =
        ∑ c' ∈ ZeroSum P' S', ∑ v ∈ V, ∏ i : Fin r, G i (merge c' v i) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun x _ => merge x.1 x.2) ?_ ?_ ?_ ?_
      · rintro ⟨c', v⟩ hx
        obtain ⟨hc', hv⟩ := Finset.mem_product.mp hx
        obtain ⟨hc'box, hc'div⟩ := Finset.mem_filter.mp hc'
        obtain ⟨hvbox, hvdiv⟩ := Finset.mem_filter.mp hv
        have hc'' := Fintype.mem_piFinset.mp hc'box
        have hv' := Fintype.mem_piFinset.mp hvbox
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun q => ?_, ?_⟩
        · unfold merge
          by_cases hqp : q = p
          · rw [hqp, Function.update_self]
            have hmem := hv' i
            by_cases hiJ : p ∈ S i
            · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, hiJ, ↓reduceIte] at hmem ⊢
              exact hmem
            · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, hiJ, ↓reduceIte] at hmem ⊢
              exact hmem
          · rw [Function.update_of_ne hqp]
            have hmem := Fintype.mem_piFinset.mp (hc'' i) q
            have hiff : q ∈ S' i ↔ q ∈ S i := by simp [S', hqp]
            simpa [hiff] using hmem
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqP'
          · simp only [merge, Function.update_self]; exact hvdiv
          · have hqp : q ≠ p := fun h => hpP' (h ▸ hqP')
            simp only [merge, Function.update_of_ne hqp]; exact hc'div q hqP'
      · rintro ⟨c₁, v₁⟩ hx₁ ⟨c₂, v₂⟩ hx₂ heq
        obtain ⟨hc₁, _⟩ := Finset.mem_product.mp hx₁
        obtain ⟨hc₂, _⟩ := Finset.mem_product.mp hx₂
        have hv : v₁ = v₂ := by
          funext i
          have := congrFun (congrFun heq i) p
          simpa [merge] using this
        have hc : c₁ = c₂ := by
          funext i q
          by_cases hqp : q = p
          · rw [hqp]
            have h1 := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc₁).1 i) p
            have h2 := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc₂).1 i) p
            have hpS' : p ∉ S' i := Finset.notMem_erase p (S i)
            simp only [hpS', ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
          · have := congrFun (congrFun heq i) q
            simpa [merge, Function.update_of_ne hqp] using this
        exact Prod.ext hc hv
      · intro c hc
        obtain ⟨hcbox, hcdiv⟩ := Finset.mem_filter.mp hc
        have hc' := Fintype.mem_piFinset.mp hcbox
        let c0 : Fin r → P0 → ℕ := fun i => Function.update (c i) p 0
        let v0 : Fin r → ℕ := fun i => c i p
        refine ⟨(c0, v0), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun q => ?_
          dsimp only [c0]
          by_cases hqp : q = p
          · rcases hqp with rfl; simp [S']
          · rw [Function.update_of_ne hqp]
            have hmem := Fintype.mem_piFinset.mp (hc' i) q
            have hiff : q ∈ S' i ↔ q ∈ S i := by simp [S', hqp]
            simpa [hiff] using hmem
        · intro q hq
          have hqp : q ≠ p := fun h => hpP' (h ▸ hq)
          simp only [c0, Function.update_of_ne hqp]; exact hcdiv q (Finset.mem_insert_of_mem hq)
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          have hmem := Fintype.mem_piFinset.mp (hc' i) p
          by_cases hiJ : p ∈ S i
          · simp only [J, v0, Finset.mem_filter, Finset.mem_univ, true_and, hiJ, ↓reduceIte] at hmem ⊢
            exact hmem
          · simp only [J, v0, Finset.mem_filter, Finset.mem_univ, true_and, hiJ, ↓reduceIte] at hmem ⊢
            exact hmem
        · exact hcdiv p (Finset.mem_insert_self p P')
        · funext i q
          unfold merge c0 v0
          by_cases hqp : q = p
          · subst hqp; simp
          · simp [Function.update_of_ne hqp]
      · intro _ _; rfl
    rw [hsplit_sum]
    -- Define the reduced function G' i u on Box (S' i)
    let G' (i : Fin r) (u : P0 → ℕ) : ℝ :=
      if p ∈ S i then Real.sqrt ((p.val : ℝ) * ∑ a ∈ Finset.range p.val, (G i (Function.update u p a)) ^ 2)
      else G i u
    have hG'_nn : ∀ i u, 0 ≤ G' i u := fun i u => by
      unfold G'; split_ifs
      · exact Real.sqrt_nonneg _
      · exact hG i u
    -- Apply single_prime_cs to inner sum for each c' in ZeroSum P' S'
    have hinner_le : ∀ c' ∈ ZeroSum P' S',
        (∑ v ∈ V, ∏ i : Fin r, G i (merge c' v i)) ≤
          (1 / (p.val : ℝ)) * ∏ i : Fin r, G' i (c' i) := by
      intro c' hc'
      have hc'box := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc').1
      -- For i not in J, v i = 0 and c' i p = 0, so merge c' v i = c' i!
      have hfactor : ∀ v ∈ V,
          (∏ i : Fin r, G i (merge c' v i)) =
          (∏ i ∈ Finset.univ \ J, G i (c' i)) * (∏ i ∈ J, G i (Function.update (c' i) p (v i))) := by
        intro v hv
        have hv' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
        rw [← Finset.prod_sdiff (Finset.subset_univ J)]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
        have hv0 : v i = 0 := Finset.mem_singleton.mp (by simpa [hiJ] using hv' i)
        have hc0 : c' i p = 0 := by
          have h := Fintype.mem_piFinset.mp (hc'box i) p
          have hpS' : p ∉ S' i := Finset.notMem_erase p (S i)
          exact Finset.mem_singleton.mp (by simpa [hpS'] using h)
        have hupd : merge c' v i = c' i := by
          unfold merge; rw [hv0, ← hc0, Function.update_eq_self]
        rw [hupd]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      have hcs := single_prime_cs hp_pos J hJ2 (fun i a => G i (Function.update (c' i) p a))
        (fun i a => hG i _)
      have hprod_out : (∏ i ∈ Finset.univ \ J, G i (c' i)) *
          ((1 / (p.val : ℝ)) * ∏ i ∈ J, Real.sqrt ((p.val : ℝ) * ∑ a ∈ Finset.range p.val,
            (G i (Function.update (c' i) p a)) ^ 2)) =
          (1 / (p.val : ℝ)) * ∏ i : Fin r, G' i (c' i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J)]
        have h1 : (∏ i ∈ Finset.univ \ J, G' i (c' i)) = ∏ i ∈ Finset.univ \ J, G i (c' i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have : p ∉ S i := by simpa [J] using (Finset.mem_sdiff.mp hi).2
          simp [G', this]
        have h2 : (∏ i ∈ J, G' i (c' i)) =
            ∏ i ∈ J, Real.sqrt ((p.val : ℝ) * ∑ a ∈ Finset.range p.val,
              (G i (Function.update (c' i) p a)) ^ 2) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have : p ∈ S i := (Finset.mem_filter.mp hi).2
          simp [G', this]
        rw [h1, h2]; ring
      rw [← hprod_out]
      exact mul_le_mul_of_nonneg_left hcs (Finset.prod_nonneg fun i _ => hG i _)
    have hstep1 : (∑ c' ∈ ZeroSum P' S', ∑ v ∈ V, ∏ i : Fin r, G i (merge c' v i)) ≤
        (1 / (p.val : ℝ)) * ∑ c' ∈ ZeroSum P' S', ∏ i : Fin r, G' i (c' i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner_le
    have hih := ih S' G' hS'_sub hdeg' hG'_nn
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left hih (by positivity))
    refine hstep2.trans (le_of_eq ?_)
    rw [Finset.prod_insert hpP', Nat.cast_mul, ← mul_assoc, one_div_mul_one_div]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hpSi : p ∈ S i
    · have hSi_eq : S i = insert p (S' i) := (Finset.insert_erase hpSi).symm
      have hpS' : p ∉ S' i := Finset.notMem_erase p (S i)
      have hG'_sq : ∀ u ∈ Box (S' i), (G' i u) ^ 2 =
          (p.val : ℝ) * ∑ a ∈ Finset.range p.val, (G i (Function.update u p a)) ^ 2 := by
        intro u _
        simp only [G', hpSi, ↓reduceIte]
        exact Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl hG'_sq, ← Finset.mul_sum]
      -- Identify Box (S i) with Box (S' i) x range p.val
      have hbox_sum : (∑ u ∈ Box (S' i), ∑ a ∈ Finset.range p.val, (G i (Function.update u p a)) ^ 2) =
          ∑ u ∈ Box (S i), (G i u) ^ 2 := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x _ => Function.update x.1 p x.2) ?_ ?_ ?_ ?_
        · rintro ⟨u, a⟩ hx
          obtain ⟨hu, ha⟩ := Finset.mem_product.mp hx
          have hu' := Fintype.mem_piFinset.mp hu
          refine Fintype.mem_piFinset.mpr fun q => ?_
          by_cases hqp : q = p
          · subst hqp; simp [hpSi, Finset.mem_range.mp ha]
          · rw [Function.update_of_ne hqp]
            have hiff : q ∈ S' i ↔ q ∈ S i := by simp [S', hqp]
            simpa [hiff] using hu' q
        · rintro ⟨u₁, a₁⟩ hx₁ ⟨u₂, a₂⟩ hx₂ heq
          obtain ⟨hu₁, _⟩ := Finset.mem_product.mp hx₁
          obtain ⟨hu₂, _⟩ := Finset.mem_product.mp hx₂
          have ha : a₁ = a₂ := by simpa using congrFun heq p
          have hu : u₁ = u₂ := by
            funext q
            by_cases hqp : q = p
            · rw [hqp]
              have h1 := Fintype.mem_piFinset.mp hu₁ p
              have h2 := Fintype.mem_piFinset.mp hu₂ p
              simp only [hpS', ↓reduceIte, Finset.mem_singleton] at h1 h2
              rw [h1, h2]
            · simpa [Function.update_of_ne hqp] using congrFun heq q
          exact Prod.ext hu ha
        · intro u hu
          have hu' := Fintype.mem_piFinset.mp hu
          refine ⟨(Function.update u p 0, u p), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun q => ?_, ?_⟩, ?_⟩
          · dsimp only
            by_cases hqp : q = p
            · rcases hqp with rfl; simp [hpS']
            · rw [Function.update_of_ne hqp]
              have hiff : q ∈ S' i ↔ q ∈ S i := by simp [S', hqp]
              simpa [hiff] using hu' q
          · simpa [hpSi] using hu' p
          · funext q
            by_cases hqp : q = p
            · rcases hqp with rfl; simp
            · simp [Function.update_of_ne hqp]
        · intro _ _; rfl
      rw [hbox_sum, hSi_eq, Finset.prod_insert hpS', Nat.cast_mul]
      congr 1; ring
    · have hS'eq : S' i = S i := Finset.erase_eq_of_notMem hpSi
      have hG'eq : ∀ u ∈ Box (S' i), G' i u = G i u := fun u _ => by simp [G', hpSi]
      rw [Finset.sum_congr rfl (fun u hu => by rw [hG'eq u hu]), hS'eq]

/-! ### Piece 5: Prime-product bound on sum over prime assignments S -/

lemma prime_assignment_sum_le {r : ℕ} (hP0 : ∀ p ∈ P0, p.Prime) (P : Finset P0) :
    (∑ S ∈ Fintype.piFinset (fun _ : Fin r => P.powerset),
      (∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
      ((∏ p ∈ (Finset.univ.biUnion S), p.val : ℕ) : ℝ)) ≤
    ∏ p ∈ P, (1 + (3 : ℝ) ^ r / (p.val : ℝ)) := by
  induction P using Finset.induction_on with
  | empty =>
    have hpi : Fintype.piFinset (fun _ : Fin r => (∅ : Finset P0).powerset) = {fun _ => ∅} := by
      ext S
      simp only [Fintype.mem_piFinset, Finset.powerset_empty, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    have hbi0 : Finset.univ.biUnion (fun _ : Fin r => (∅ : Finset P0)) = ∅ := by ext x; simp
    rw [hpi, Finset.sum_singleton, Finset.prod_empty, hbi0]
    simp
  | insert p P' hpP' ih =>
    let mkS (S' : Fin r → Finset P0) (J : Finset (Fin r)) : Fin r → Finset P0 :=
      fun i => if i ∈ J then insert p (S' i) else S' i
    have hbij :
        (∑ S ∈ Fintype.piFinset (fun _ : Fin r => (insert p P').powerset),
          (∏ i : Fin r, ∏ q ∈ S i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) /
          ((∏ q ∈ (Finset.univ.biUnion S), q.val : ℕ) : ℝ)) =
        (∑ S' ∈ Fintype.piFinset (fun _ : Fin r => P'.powerset),
          (∏ i : Fin r, ∏ q ∈ S' i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) /
          ((∏ q ∈ (Finset.univ.biUnion S'), q.val : ℕ) : ℝ)) *
        (1 + (1 / (p.val : ℝ)) * ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card) := by
      rw [Finset.sum_mul]
      have hrhs : ∀ S' ∈ Fintype.piFinset (fun _ : Fin r => P'.powerset),
          ((∏ i : Fin r, ∏ q ∈ S' i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) /
            ((∏ q ∈ (Finset.univ.biUnion S'), q.val : ℕ) : ℝ)) *
          (1 + (1 / (p.val : ℝ)) * ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
            ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card) =
          ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ i : Fin r, ∏ q ∈ mkS S' J i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) /
            ((∏ q ∈ (Finset.univ.biUnion (mkS S' J)), q.val : ℕ) : ℝ) := by
        intro S' hS'
        have hS'sub : ∀ i, S' i ⊆ P' := fun i => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS' i)
        have hp_nmem : ∀ i, p ∉ S' i := fun i h => hpP' (hS'sub i h)
        have hp_nbi : p ∉ Finset.univ.biUnion S' := by
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
          exact hp_nmem
        have hpow_split : (Finset.univ : Finset (Fin r)).powerset =
            insert ∅ ((Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty) := by
          ext J
          simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_filter,
            true_and, true_iff]
          exact Finset.eq_empty_or_nonempty J
        conv_rhs => rw [hpow_split, Finset.sum_insert (by simp)]
        have h0 : mkS S' ∅ = S' := by funext i; simp [mkS]
        rw [h0, mul_add, mul_one, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
        have hbi : Finset.univ.biUnion (mkS S' J) = insert p (Finset.univ.biUnion S') := by
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, mkS]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hiJ : i ∈ J
            · rw [if_pos hiJ] at hi
              rcases Finset.mem_insert.mp hi with rfl | hqS'
              · left; rfl
              · right; exact ⟨i, hqS'⟩
            · rw [if_neg hiJ] at hi; right; exact ⟨i, hi⟩
          · rintro (rfl | ⟨i, hi⟩)
            · obtain ⟨i, hiJ⟩ := hJne; exact ⟨i, by simp [hiJ]⟩
            · refine ⟨i, ?_⟩; split_ifs; exact Finset.mem_insert_of_mem hi; exact hi
        have hnum : (∏ i : Fin r, ∏ q ∈ mkS S' J i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) =
            (∏ i : Fin r, ∏ q ∈ S' i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) *
            ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card := by
          have h1 : ∀ i : Fin r, (∏ q ∈ mkS S' J i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) =
              (∏ q ∈ S' i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) *
              (if i ∈ J then ((p.val : ℝ) / ((p.val : ℝ) - 1)) else 1) := by
            intro i; unfold mkS
            by_cases hiJ : i ∈ J
            · rw [if_pos hiJ, if_pos hiJ, Finset.prod_insert (hp_nmem i)]; ring
            · rw [if_neg hiJ, if_neg hiJ, mul_one]
          simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
            Finset.prod_const]
        rw [hbi, Finset.prod_insert hp_nbi, Nat.cast_mul, hnum]
        ring
      rw [Finset.sum_congr rfl hrhs, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun x _ => mkS x.1 x.2) ?_ ?_ ?_ ?_
      · rintro ⟨S', J⟩ hx
        obtain ⟨hS', _⟩ := Finset.mem_product.mp hx
        refine Fintype.mem_piFinset.mpr fun i => Finset.mem_powerset.mpr ?_
        have hsub := Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS' i)
        unfold mkS; split_ifs
        · exact Finset.insert_subset_insert p hsub
        · exact hsub.trans (Finset.subset_insert p P')
      · rintro ⟨S₁, J₁⟩ hx₁ ⟨S₂, J₂⟩ hx₂ heq
        obtain ⟨hS₁, _⟩ := Finset.mem_product.mp hx₁
        obtain ⟨hS₂, _⟩ := Finset.mem_product.mp hx₂
        have hp1 : ∀ i, p ∉ S₁ i := fun i h => hpP' (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS₁ i) h)
        have hp2 : ∀ i, p ∉ S₂ i := fun i h => hpP' (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS₂ i) h)
        have hJ : J₁ = J₂ := by
          ext i
          have hmem := congrArg (p ∈ ·) (congrFun heq i)
          simp only [mkS] at hmem
          by_cases h1 : i ∈ J₁ <;> by_cases h2 : i ∈ J₂ <;> simp_all
        subst hJ
        have hS : S₁ = S₂ := by
          funext i
          have hfi := congrFun heq i
          simp only [mkS] at hfi
          by_cases h1 : i ∈ J₁
          · rw [if_pos h1, if_pos h1] at hfi
            have h := congrArg (·.erase p) hfi
            simpa [Finset.erase_insert (hp1 i), Finset.erase_insert (hp2 i)] using h
          · simpa [h1] using hfi
        exact Prod.ext hS rfl
      · intro S hS
        let S' : Fin r → Finset P0 := fun i => (S i).erase p
        let J : Finset (Fin r) := Finset.univ.filter fun i => p ∈ S i
        refine ⟨(S', J), Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_powerset.mpr ?_,
          Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
        · intro q hq
          obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
          exact (Finset.mem_insert.mp (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS i) hqS)).resolve_left hne
        · funext i; unfold mkS S' J
          by_cases hi : p ∈ S i
          · simp [hi, Finset.insert_erase hi]
          · simp [hi]
      · intro _ _; rfl
    rw [hbij, Finset.prod_insert hpP']
    have hfac_le :
        1 + (1 / (p.val : ℝ)) * ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card ≤
        1 + (3 : ℝ) ^ r / (p.val : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
      have hfrac_le2 : (p.val : ℝ) / ((p.val : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hfrac_nn : 0 ≤ (p.val : ℝ) / ((p.val : ℝ) - 1) := by
        exact div_nonneg (by linarith) (by linarith)
      have hsum_le : (∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card) ≤ (3 : ℝ) ^ r := by
        calc (∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
              ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card)
            ≤ ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
              ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset, (2 : ℝ) ^ J.card :=
              Finset.sum_le_sum fun J _ => pow_le_pow_left₀ hfrac_nn hfrac_le2 _
          _ = ((2 : ℝ) + 1) ^ r := by
              have h := (Finset.prod_add (s := (Finset.univ : Finset (Fin r))) (f := fun _ => (2 : ℝ)) (g := fun _ => (1 : ℝ)))
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h
              rw [h]
          _ = (3 : ℝ) ^ r := by norm_num
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (p.val : ℝ))
      linarith [show 1 / (p.val : ℝ) * (3 : ℝ) ^ r = (3 : ℝ) ^ r / (p.val : ℝ) by ring]
    have hnn1 : 0 ≤ ∑ S' ∈ Fintype.piFinset (fun _ : Fin r => P'.powerset),
        (∏ i : Fin r, ∏ q ∈ S' i, ((q.val : ℝ) / ((q.val : ℝ) - 1))) /
        ((∏ q ∈ (Finset.univ.biUnion S'), q.val : ℕ) : ℝ) := by
      refine Finset.sum_nonneg fun S' _ => div_nonneg ?_ (by positivity)
      refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun q _ => ?_
      have hq2 : (2 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast (hP0 q.val q.property).two_le
      exact div_nonneg (by linarith) (by linarith)
    have hnn_fac : 0 ≤ 1 + (1 / (p.val : ℝ)) *
        ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card := by
      have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
      have hfrac_nn : 0 ≤ (p.val : ℝ) / ((p.val : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      have hsum_nn : 0 ≤ ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset.filter Finset.Nonempty,
          ((p.val : ℝ) / ((p.val : ℝ) - 1)) ^ J.card :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hfrac_nn _
      have hdiv_nn : 0 ≤ 1 / (p.val : ℝ) := by positivity
      linarith [mul_nonneg hdiv_nn hsum_nn]
    rw [mul_comm (1 + (3 : ℝ) ^ r / (p.val : ℝ))]
    exact mul_le_mul ih hfac_le hnn_fac (by positivity)

end PrimeIndexed


lemma eChar_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    eChar (∑ i ∈ s, f i) = ∏ i ∈ s, eChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]


/-! ### Piece 2A: Single-prime character orthogonality and localFactor expansion -/

lemma eChar_sum_range_int {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (∑ a ∈ Finset.range p, eChar ((a : ℝ) * ((m : ℝ) / (p : ℝ)))) =
      if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hterm : ∀ a ∈ Finset.range p, eChar ((a : ℝ) * (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ)) = 1 := by
      intro a _
      have heq : (a : ℝ) * (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [heq, eChar_int]
    have hterm' : ∀ a ∈ Finset.range p, eChar ((a : ℝ) * ((((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ))) = 1 := by
      intro a ha
      rw [← mul_div_assoc]; exact hterm a ha
    rw [Finset.sum_congr rfl hterm', Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : eChar ((m : ℝ) / (p : ℝ)) ≠ 1 := by
      intro heq
      have hfr := (eChar_eq_one_iff _).mp heq
      have hfloor : (m : ℝ) / (p : ℝ) = (⌊(m : ℝ) / (p : ℝ)⌋ : ℝ) := by
        linarith [Int.fract_add_floor ((m : ℝ) / (p : ℝ))]
      have hmul : (m : ℝ) = (⌊(m : ℝ) / (p : ℝ)⌋ : ℝ) * (p : ℝ) := by
        rwa [div_eq_iff hp_pos.ne'] at hfloor
      have hmul_z : m = ⌊(m : ℝ) / (p : ℝ)⌋ * (p : ℤ) := by exact_mod_cast hmul
      exact hdvd ⟨⌊(m : ℝ) / (p : ℝ)⌋, by linarith⟩
    simp_rw [eChar_nat_mul]
    rw [geom_sum_eq hne p, ← eChar_nat_mul]
    have hpm : (p : ℝ) * ((m : ℝ) / (p : ℝ)) = (m : ℝ) := by field_simp
    rw [hpm, eChar_int, sub_self, zero_div]

lemma eChar_sum_Ico_prime {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((m : ℝ) / (p : ℝ)))) =
      if (p : ℤ) ∣ m then ((p : ℂ) - 1) else -1 := by
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos; omega
  have htot := eChar_sum_range_int hp m
  rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, eChar_zero] at htot
  split_ifs at htot ⊢ <;> linear_combination htot

lemma localFactor_eq_char_sum {r p : ℕ} (hp : p.Prime) (d : Fin r → ℕ)
    (hd : Function.Injective d) (T : Finset (Fin r)) :
    (localFactor (T.image d) p : ℂ) =
      ∑ I ∈ T.powerset, ((-1 : ℂ) / ((p : ℂ) - 1)) ^ I.card *
        ∑ v ∈ (Fintype.piFinset fun i : Fin r => if i ∈ I then Finset.Ico 1 p else {0}).filter
            (fun v => p ∣ ∑ i : Fin r, v i),
          eChar (∑ i : Fin r, (d i : ℝ) * ((v i : ℝ) / (p : ℝ))) := by
  have hp_pos_n : 0 < p := hp.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hpm1_ne : (p : ℂ) - 1 ≠ 0 := by
    have : ((p : ℝ) - 1) ≠ 0 := by linarith
    exact_mod_cast this
  -- Step 1: Express LHS as (1/p) * sum_{x < p} prod_{i in T} (1 - 1/(p-1) * sum_{1 <= a < p} e(a(d_i - x)/p))
  have hstep1 : (localFactor (T.image d) p : ℂ) =
      (1 / (p : ℂ)) * ∑ x ∈ Finset.range p,
        ∏ i ∈ T, (1 + ((-1 : ℂ) / ((p : ℂ) - 1)) *
          ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) := by
    have hinner : ∀ x ∈ Finset.range p,
        (∏ i ∈ T, (1 + ((-1 : ℂ) / ((p : ℂ) - 1)) *
          ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ))))) =
        if x ∈ (T.image d).image (· % p) then 0 else ((p : ℂ) / ((p : ℂ) - 1)) ^ T.card := by
      intro x hx
      have hx_lt : x < p := Finset.mem_range.mp hx
      have hfac : ∀ i ∈ T,
          (1 + ((-1 : ℂ) / ((p : ℂ) - 1)) *
            ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) =
          if d i % p = x then 0 else (p : ℂ) / ((p : ℂ) - 1) := by
        intro i _
        rw [eChar_sum_Ico_prime hp]
        have hdvd_iff : ((p : ℤ) ∣ (d i : ℤ) - (x : ℤ)) ↔ d i % p = x := by
          rw [← Int.modEq_iff_dvd]
          have h1 : (x : ℤ) % (p : ℤ) = (x : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx_lt)
          rw [Int.ModEq, h1]
          constructor
          · intro h; have : ((d i % p : ℕ) : ℤ) = (x : ℤ) := by simpa using h.symm
            exact_mod_cast this
          · intro h; rw [← h]; simp
        split_ifs with h1 h2 h2
        · field_simp [hpm1_ne]; ring
        · exact absurd (hdvd_iff.mp h1) h2
        · exact absurd (hdvd_iff.mpr h2) h1
        · field_simp [hpm1_ne]; ring
      rw [Finset.prod_congr rfl hfac]
      by_cases hmem : x ∈ (T.image d).image (· % p)
      · rw [if_pos hmem]
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.prod_eq_zero hiT (by simp)
      · rw [if_neg hmem]
        have hnone : ∀ i ∈ T, d i % p ≠ x := fun i hi heq =>
          hmem (Finset.mem_image.mpr ⟨d i, Finset.mem_image_of_mem d hi, heq⟩)
        rw [Finset.prod_congr rfl (fun i hi => if_neg (hnone i hi)), Finset.prod_const]
    rw [Finset.sum_congr rfl hinner]
    set R := (T.image d).image (· % p)
    have hRsub : R ⊆ Finset.range p := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt y hp_pos_n)
    have hsum_ite : (∑ x ∈ Finset.range p, if x ∈ R then (0 : ℂ) else ((p : ℂ) / ((p : ℂ) - 1)) ^ T.card) =
        (((p - R.card : ℕ) : ℂ)) * ((p : ℂ) / ((p : ℂ) - 1)) ^ T.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : (Finset.range p).filter (fun x => x ∉ R) = Finset.range p \ R := by
        ext x; simp [Finset.mem_sdiff]
      rw [hfilt, Finset.card_sdiff_of_subset hRsub, Finset.card_range]
    rw [hsum_ite]
    unfold localFactor
    rw [Finset.card_image_of_injective T hd]
    have hRle : R.card ≤ p := by simpa [Finset.card_range] using Finset.card_le_card hRsub
    have hReq : ((T.image d).image fun j => j % p) = R := rfl
    rw [hReq]
    push_cast
    rw [Nat.cast_sub hRle]
    have hden_eq : (1 - (1 : ℂ) / (p : ℂ)) = ((p : ℂ) - 1) / (p : ℂ) := by
      field_simp [hp_ne]
    rw [hden_eq, div_pow, div_pow]
    field_simp [hp_ne, hpm1_ne]
  -- Step 2: Expand prod_{i in T} (1 + ...) over I in T.powerset and swap sum over x inside!
  rw [hstep1]
  have hexpand : ∀ x ∈ Finset.range p,
      (∏ i ∈ T, (1 + ((-1 : ℂ) / ((p : ℂ) - 1)) *
        ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ))))) =
      ∑ I ∈ T.powerset, ((-1 : ℂ) / ((p : ℂ) - 1)) ^ I.card *
        ∑ v ∈ Fintype.piFinset (fun i : Fin r => if i ∈ I then Finset.Ico 1 p else {0}),
          eChar (∑ i : Fin r, (d i : ℝ) * ((v i : ℝ) / (p : ℝ))) *
          eChar ((x : ℝ) * (((-(∑ i : Fin r, v i : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
    intro x _
    have hcomm : ∀ i ∈ T,
        (1 + ((-1 : ℂ) / ((p : ℂ) - 1)) *
          ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) =
        (((-1 : ℂ) / ((p : ℂ) - 1)) *
          ∑ a ∈ Finset.Ico 1 p, eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) + 1 :=
      fun _ _ => add_comm _ _
    rw [Finset.prod_congr rfl hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun I hI => ?_
    simp only [Finset.prod_const_one, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    -- Expand prod_{i in I} sum_{a in Ico 1 p} ... into sum over piFinset!
    let term (i : Fin r) (a : ℕ) : ℂ :=
      if i ∈ I then eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) else 1
    have hprod_eq : (∏ i ∈ I, ∑ a ∈ Finset.Ico 1 p,
        eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ)))) =
        ∏ i : Fin r, ∑ a ∈ (if i ∈ I then Finset.Ico 1 p else {0}), term i a := by
      have h1 : ∀ i : Fin r, (∑ a ∈ (if i ∈ I then Finset.Ico 1 p else ({0} : Finset ℕ)), term i a) =
          if i ∈ I then ∑ a ∈ Finset.Ico 1 p,
            eChar ((a : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) else 1 := by
        intro i; by_cases hi : i ∈ I <;> simp [term, hi]
      simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
    rw [hprod_eq, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := Fintype.mem_piFinset.mp hv
    have hprod_v : (∏ i : Fin r, term i (v i)) =
        ∏ i : Fin r, eChar ((v i : ℝ) * ((((d i : ℤ) - (x : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · simp [term, hi]
      · have hv0 : v i = 0 := Finset.mem_singleton.mp (by simpa [hi] using hv' i)
        simp [term, hi, hv0, eChar_zero]
    rw [hprod_v, ← eChar_sum, ← eChar_add]
    congr 1
    push_cast
    rw [neg_div, mul_neg, Finset.sum_div, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (p : ℂ)), mul_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (p : ℂ)), mul_assoc]
  rw [eChar_sum_range_int hp (-(∑ i : Fin r, v i : ℤ))]
  have hdvd_iff : ((p : ℤ) ∣ -(∑ i : Fin r, (v i : ℤ))) ↔ p ∣ ∑ i : Fin r, v i := by
    rw [dvd_neg, ← Nat.cast_sum, Int.natCast_dvd_natCast]
  split_ifs with h1 h2 h2
  · field_simp [hp_ne]
  · exact absurd (hdvd_iff.mp h1) h2
  · exact absurd (hdvd_iff.mpr h2) h1
  · simp

/-! ### Piece 2B: Multi-prime expansion and inclusion-exclusion for centered_P -/

section MultiPrime

variable {P0 : Finset ℕ}

def NZBox {r : ℕ} (S : Fin r → Finset P0) : Finset (Fin r → P0 → ℕ) :=
  Fintype.piFinset fun i : Fin r =>
    Fintype.piFinset fun p : P0 => if p ∈ S i then Finset.Ico 1 p.val else {0}

def NZZeroSum {r : ℕ} (P : Finset P0) (S : Fin r → Finset P0) : Finset (Fin r → P0 → ℕ) :=
  (NZBox S).filter fun c => ∀ p ∈ P, p.val ∣ ∑ i : Fin r, c i p

lemma prod_localFactor_eq_char_sum {r : ℕ} (hP0 : ∀ p ∈ P0, p.Prime)
    (d : Fin r → ℕ) (hd : Function.Injective d) (T : Finset (Fin r)) :
    ∀ P : Finset P0,
      (∏ p ∈ P, (localFactor (T.image d) p.val : ℂ)) =
        ∑ S ∈ Fintype.piFinset (fun i : Fin r => if i ∈ T then P.powerset else {∅}),
          (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum P S,
            eChar (∑ i : Fin r, (d i : ℝ) * angle (c i)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    have hpi : Fintype.piFinset (fun i : Fin r => if i ∈ T then (∅ : Finset P0).powerset else {∅}) =
        {fun _ => ∅} := by
      ext S
      simp only [Fintype.mem_piFinset, Finset.powerset_empty, ite_self, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    have hzs : NZZeroSum (∅ : Finset P0) (fun _ : Fin r => (∅ : Finset P0)) = {fun _ _ => 0} := by
      ext c
      simp only [NZZeroSum, NZBox, Finset.mem_filter, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, and_true, Fintype.mem_piFinset, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun h => funext fun i => funext fun p => h i p, fun h i p => congrFun (congrFun h i) p⟩
    rw [Finset.prod_empty, hpi, Finset.sum_singleton, hzs, Finset.sum_singleton]
    simp [angle, eChar_zero]
  | insert p P' hpP' ih =>
    rw [Finset.prod_insert hpP', ih, localFactor_eq_char_sum (hP0 p.val p.property) d hd T]
    -- Product of two sums = sum over (I, S') of product!
    have hprod_sums :
        (∑ I ∈ T.powerset, ((-1 : ℂ) / ((p.val : ℂ) - 1)) ^ I.card *
          ∑ v ∈ (Fintype.piFinset fun i : Fin r => if i ∈ I then Finset.Ico 1 p.val else {0}).filter
              (fun v => p.val ∣ ∑ i : Fin r, v i),
            eChar (∑ i : Fin r, (d i : ℝ) * ((v i : ℝ) / (p.val : ℝ)))) *
        (∑ S' ∈ Fintype.piFinset (fun i : Fin r => if i ∈ T then P'.powerset else {∅}),
          (∏ i : Fin r, ∏ q ∈ S' i, ((-1 : ℂ) / ((q.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum P' S', eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))) =
        ∑ x ∈ T.powerset ×ˢ Fintype.piFinset (fun i : Fin r => if i ∈ T then P'.powerset else {∅}),
          (((-1 : ℂ) / ((p.val : ℂ) - 1)) ^ x.1.card *
            ∑ v ∈ (Fintype.piFinset fun i : Fin r => if i ∈ x.1 then Finset.Ico 1 p.val else {0}).filter
                (fun v => p.val ∣ ∑ i : Fin r, v i),
              eChar (∑ i : Fin r, (d i : ℝ) * ((v i : ℝ) / (p.val : ℝ)))) *
          ((∏ i : Fin r, ∏ q ∈ x.2 i, ((-1 : ℂ) / ((q.val : ℂ) - 1))) *
            ∑ c ∈ NZZeroSum P' x.2, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => Finset.mul_sum _ _ _
    rw [hprod_sums]
    let mkS (I : Finset (Fin r)) (S' : Fin r → Finset P0) : Fin r → Finset P0 :=
      fun i => if i ∈ I then insert p (S' i) else S' i
    let merge (v : Fin r → ℕ) (c' : Fin r → P0 → ℕ) : Fin r → P0 → ℕ :=
      fun i => Function.update (c' i) p (v i)
    refine Finset.sum_bij (fun x _ => mkS x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨I, S'⟩ hx
      obtain ⟨hI, hS'⟩ := Finset.mem_product.mp hx
      have hIT : I ⊆ T := Finset.mem_powerset.mp hI
      have hS'' := Fintype.mem_piFinset.mp hS'
      refine Fintype.mem_piFinset.mpr fun i => ?_
      unfold mkS
      by_cases hiT : i ∈ T
      · have hS'i : S' i ⊆ P' := Finset.mem_powerset.mp (by simpa [hiT] using hS'' i)
        simp only [hiT, ↓reduceIte, Finset.mem_powerset]
        by_cases hiI : i ∈ I
        · rw [if_pos hiI]; exact Finset.insert_subset_insert p hS'i
        · rw [if_neg hiI]; exact hS'i.trans (Finset.subset_insert p P')
      · have hiI : i ∉ I := fun h => hiT (hIT h)
        have hS'i : S' i = ∅ := Finset.mem_singleton.mp (by simpa [hiT] using hS'' i)
        simp [hiT, hiI, hS'i]
    · rintro ⟨I₁, S₁⟩ hx₁ ⟨I₂, S₂⟩ hx₂ heq
      obtain ⟨_, hS₁⟩ := Finset.mem_product.mp hx₁
      obtain ⟨_, hS₂⟩ := Finset.mem_product.mp hx₂
      have hp1 : ∀ i, p ∉ S₁ i := fun i h => by
        have hm := Fintype.mem_piFinset.mp hS₁ i
        split_ifs at hm
        · exact hpP' (Finset.mem_powerset.mp hm h)
        · dsimp only at hm; rw [Finset.mem_singleton.mp hm] at h; exact Finset.notMem_empty p h
      have hp2 : ∀ i, p ∉ S₂ i := fun i h => by
        have hm := Fintype.mem_piFinset.mp hS₂ i
        split_ifs at hm
        · exact hpP' (Finset.mem_powerset.mp hm h)
        · dsimp only at hm; rw [Finset.mem_singleton.mp hm] at h; exact Finset.notMem_empty p h
      have hI : I₁ = I₂ := by
        ext i
        have hm := congrArg (p ∈ ·) (congrFun heq i)
        simp only [mkS] at hm
        by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · rw [if_pos h1, if_neg h2] at hm
          exact absurd (hm.mp (Finset.mem_insert_self p _)) (hp2 i)
        · rw [if_neg h1, if_pos h2] at hm
          exact absurd (hm.mpr (Finset.mem_insert_self p _)) (hp1 i)
        · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      subst hI
      have hS : S₁ = S₂ := by
        funext i
        have hm := congrFun heq i
        simp only [mkS] at hm
        by_cases h1 : i ∈ I₁
        · rw [if_pos h1, if_pos h1] at hm
          have he := congrArg (·.erase p) hm
          simpa [Finset.erase_insert (hp1 i), Finset.erase_insert (hp2 i)] using he
        · rwa [if_neg h1, if_neg h1] at hm
      exact Prod.ext rfl hS
    · intro S hS
      have hS' := Fintype.mem_piFinset.mp hS
      let I : Finset (Fin r) := Finset.univ.filter fun i => p ∈ S i
      let S' : Fin r → Finset P0 := fun i => (S i).erase p
      refine ⟨(I, S'), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun i hi => ?_,
        Fintype.mem_piFinset.mpr fun i => ?_⟩, ?_⟩
      · have hpSi : p ∈ S i := (Finset.mem_filter.mp hi).2
        by_contra hiT
        have h := hS' i
        simp only [hiT, ↓reduceIte, Finset.mem_singleton] at h
        rw [h] at hpSi; exact Finset.notMem_empty p hpSi
      · have h := hS' i
        by_cases hiT : i ∈ T
        · simp only [hiT, ↓reduceIte, Finset.mem_powerset] at h ⊢
          intro q hq
          obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
          exact (Finset.mem_insert.mp (h hqS)).resolve_left hne
        · simp only [hiT, ↓reduceIte, Finset.mem_singleton] at h ⊢
          simp [S', h]
      · funext i; unfold mkS I S'
        by_cases hpSi : p ∈ S i
        · simp [hpSi, Finset.insert_erase hpSi]
        · simp [hpSi]
    · rintro ⟨I, S'⟩ hx
      obtain ⟨_, hS'⟩ := Finset.mem_product.mp hx
      have hp_nmem : ∀ i, p ∉ S' i := fun i h => by
        have hm := Fintype.mem_piFinset.mp hS' i
        split_ifs at hm
        · exact hpP' (Finset.mem_powerset.mp hm h)
        · dsimp only at hm; rw [Finset.mem_singleton.mp hm] at h; exact Finset.notMem_empty p h
      -- Show coefficient matches and inner sum matches!
      have hcoeff : ((-1 : ℂ) / ((p.val : ℂ) - 1)) ^ I.card *
          (∏ i : Fin r, ∏ q ∈ S' i, ((-1 : ℂ) / ((q.val : ℂ) - 1))) =
          ∏ i : Fin r, ∏ q ∈ mkS I S' i, ((-1 : ℂ) / ((q.val : ℂ) - 1)) := by
        have h1 : ∀ i : Fin r, (∏ q ∈ mkS I S' i, ((-1 : ℂ) / ((q.val : ℂ) - 1))) =
            (if i ∈ I then ((-1 : ℂ) / ((p.val : ℂ) - 1)) else 1) *
            ∏ q ∈ S' i, ((-1 : ℂ) / ((q.val : ℂ) - 1)) := by
          intro i; unfold mkS
          by_cases hiI : i ∈ I
          · rw [if_pos hiI, if_pos hiI, Finset.prod_insert (hp_nmem i)]
          · rw [if_neg hiI, if_neg hiI, one_mul]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
          Finset.prod_const]
      rw [mul_mul_mul_comm, hcoeff]
      congr 1
      -- Bijection between V_I x NZZeroSum P' S' and NZZeroSum (insert p P') (mkS I S')
      let VI := (Fintype.piFinset fun i : Fin r => if i ∈ I then Finset.Ico 1 p.val else {0}).filter
        (fun v => p.val ∣ ∑ i : Fin r, v i)
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun x _ => merge x.1 x.2) ?_ ?_ ?_ ?_
      · rintro ⟨v, c'⟩ hy
        obtain ⟨hv, hc'⟩ := Finset.mem_product.mp hy
        obtain ⟨hvbox, hvdiv⟩ := Finset.mem_filter.mp hv
        obtain ⟨hc'box, hc'div⟩ := Finset.mem_filter.mp hc'
        have hv' := Fintype.mem_piFinset.mp hvbox
        have hc'' := Fintype.mem_piFinset.mp hc'box
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun q => ?_, ?_⟩
        · unfold merge mkS
          by_cases hqp : q = p
          · subst hqp; rw [Function.update_self]
            by_cases hiI : i ∈ I
            · simp only [hiI, ↓reduceIte, Finset.mem_insert, true_or]
              simpa [hiI] using hv' i
            · simp only [hiI, ↓reduceIte, hp_nmem i]
              simpa [hiI] using hv' i
          · rw [Function.update_of_ne hqp]
            have hiff : q ∈ (if i ∈ I then insert p (S' i) else S' i) ↔ q ∈ S' i := by
              split_ifs <;> simp [hqp]
            simpa [hiff] using Fintype.mem_piFinset.mp (hc'' i) q
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqP'
          · simp only [merge, Function.update_self]; exact hvdiv
          · have hqp : q ≠ p := fun h => hpP' (h ▸ hqP')
            simp only [merge, Function.update_of_ne hqp]; exact hc'div q hqP'
      · rintro ⟨v₁, c₁⟩ hy₁ ⟨v₂, c₂⟩ hy₂ heq
        obtain ⟨_, hc₁⟩ := Finset.mem_product.mp hy₁
        obtain ⟨_, hc₂⟩ := Finset.mem_product.mp hy₂
        have hv : v₁ = v₂ := by
          funext i; simpa [merge] using congrFun (congrFun heq i) p
        have hc : c₁ = c₂ := by
          funext i q
          by_cases hqp : q = p
          · rw [hqp]
            have h1 := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc₁).1 i) p
            have h2 := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc₂).1 i) p
            simp only [hp_nmem i, ↓reduceIte, Finset.mem_singleton] at h1 h2
            rw [h1, h2]
          · simpa [merge, Function.update_of_ne hqp] using congrFun (congrFun heq i) q
        exact Prod.ext hv hc
      · intro c hc
        obtain ⟨hcbox, hcdiv⟩ := Finset.mem_filter.mp hc
        have hc' := Fintype.mem_piFinset.mp hcbox
        let v0 : Fin r → ℕ := fun i => c i p
        let c0 : Fin r → P0 → ℕ := fun i => Function.update (c i) p 0
        refine ⟨(v0, c0), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩, ?_⟩
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          have hm := Fintype.mem_piFinset.mp (hc' i) p
          unfold mkS at hm; dsimp only [v0]
          by_cases hiI : i ∈ I
          · simp only [hiI, ↓reduceIte, Finset.mem_insert, true_or] at hm ⊢; exact hm
          · simp only [hiI, ↓reduceIte, hp_nmem i] at hm ⊢; exact hm
        · exact hcdiv p (Finset.mem_insert_self p P')
        · refine Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun q => ?_
          dsimp only [c0]
          by_cases hqp : q = p
          · rw [hqp]; simp [hp_nmem i]
          · rw [Function.update_of_ne hqp]
            have hm := Fintype.mem_piFinset.mp (hc' i) q
            have hiff : q ∈ mkS I S' i ↔ q ∈ S' i := by unfold mkS; split_ifs <;> simp [hqp]
            simpa [hiff] using hm
        · intro q hq
          have hqp : q ≠ p := fun h => hpP' (h ▸ hq)
          simp only [c0, Function.update_of_ne hqp]; exact hcdiv q (Finset.mem_insert_of_mem hq)
        · funext i q; unfold merge v0 c0
          by_cases hqp : q = p
          · subst hqp; simp
          · simp [Function.update_of_ne hqp]
      · rintro ⟨v, c'⟩ hy
        obtain ⟨_, hc'⟩ := Finset.mem_product.mp hy
        have hc'0 : ∀ i, c' i p = 0 := fun i => by
          have hm := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc').1 i) p
          exact Finset.mem_singleton.mp (by simpa [hp_nmem i] using hm)
        rw [← eChar_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hang : angle (merge v c' i) = (v i : ℝ) / (p.val : ℝ) + angle (c' i) := by
          unfold angle merge
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          simp only [Function.update_self, hc'0 i, Nat.cast_zero, zero_div, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
        rw [hang]; ring

lemma centered_P_eq_char_sum {r : ℕ} (hP0 : ∀ p ∈ P0, p.Prime)
    (P : Finset P0) (d : Fin r → ℕ) (hd : Function.Injective d) :
    (∑ D ∈ (Finset.univ.image d).powerset, (-1 : ℂ) ^ ((Finset.univ.image d).card - D.card) *
      ∏ p ∈ P, (localFactor D p.val : ℂ)) =
    ∑ S ∈ Fintype.piFinset (fun _ : Fin r => P.powerset.filter Finset.Nonempty),
      (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
      ∑ c ∈ NZZeroSum P S,
        eChar (∑ i : Fin r, (d i : ℝ) * angle (c i)) := by
  have hpow_bij :
      (∑ D ∈ (Finset.univ.image d).powerset, (-1 : ℂ) ^ ((Finset.univ.image d).card - D.card) *
        ∏ p ∈ P, (localFactor D p.val : ℂ)) =
      ∑ T ∈ (Finset.univ : Finset (Fin r)).powerset, (-1 : ℂ) ^ (r - T.card) *
        ∏ p ∈ P, (localFactor (T.image d) p.val : ℂ) := by
    symm
    refine Finset.sum_bij (fun T _ => T.image d) ?_ ?_ ?_ ?_
    · intro T _; exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ T))
    · intro T₁ _ T₂ _ heq
      ext i
      have h := Finset.ext_iff.mp heq (d i)
      simp only [Finset.mem_image] at h
      constructor
      · intro hi; obtain ⟨j, hj, hjd⟩ := h.mp ⟨i, hi, rfl⟩; rwa [hd hjd] at hj
      · intro hi; obtain ⟨j, hj, hjd⟩ := h.mpr ⟨i, hi, rfl⟩; rwa [hd hjd] at hj
    · intro D hD
      have hDsub := Finset.mem_powerset.mp hD
      let T := Finset.univ.filter fun i : Fin r => d i ∈ D
      refine ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hDsub hx); exact ⟨i, hx, rfl⟩
    · intro T _
      rw [Finset.card_image_of_injective _ hd, Finset.card_image_of_injective _ hd,
          Finset.card_univ, Fintype.card_fin]
  rw [hpow_bij]
  simp_rw [prod_localFactor_eq_char_sum hP0 d hd _ P]
  -- Swap sum over T and S!
  let AllS := Fintype.piFinset fun _ : Fin r => P.powerset
  have hsub_all : ∀ T : Finset (Fin r),
      Fintype.piFinset (fun i : Fin r => if i ∈ T then P.powerset else {∅}) =
      AllS.filter (fun S => ∀ i : Fin r, (S i).Nonempty → i ∈ T) := by
    intro T; ext S
    simp only [AllS, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i hne => ?_⟩
      · have hi := h i; split_ifs at hi
        · exact Finset.mem_powerset.mp hi
        · rw [Finset.mem_singleton.mp hi]; exact Finset.empty_subset _
      · by_contra hiT
        have hi := h i; simp only [hiT, ↓reduceIte, Finset.mem_singleton] at hi
        exact hne.ne_empty hi
    · rintro ⟨hsub, hne⟩ i
      by_cases hiT : i ∈ T
      · simp [hiT, hsub i]
      · simp only [hiT, ↓reduceIte, Finset.mem_singleton]
        by_contra hne'
        exact hiT (hne i (Finset.nonempty_iff_ne_empty.mpr hne'))
  simp_rw [hsub_all, Finset.sum_filter]
  have hmul_in : ∀ T : Finset (Fin r),
      (-1 : ℂ) ^ (r - T.card) *
        ∑ S ∈ AllS, (if ∀ i : Fin r, (S i).Nonempty → i ∈ T then
          (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum P S, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))
        else 0) =
      ∑ S ∈ AllS, (-1 : ℂ) ^ (r - T.card) *
        if ∀ i : Fin r, (S i).Nonempty → i ∈ T then
          (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum P S, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))
        else 0 := fun T => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun T _ => hmul_in T]
  rw [Finset.sum_comm]
  -- Pull out S-dependent term and evaluate alternating sum over T
  have hinner : ∀ S ∈ AllS,
      (∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : ℂ) ^ (r - T.card) *
        if ∀ i : Fin r, (S i).Nonempty → i ∈ T then
          (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum P S, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))
        else 0) =
      if ∀ i : Fin r, (S i).Nonempty then
        (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
        ∑ c ∈ NZZeroSum P S, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))
      else 0 := by
    intro S _
    set val := (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
      ∑ c ∈ NZZeroSum P S, eChar (∑ i : Fin r, (d i : ℝ) * angle (c i))
    have hpull : (∑ T ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : ℂ) ^ (r - T.card) * if ∀ i : Fin r, (S i).Nonempty → i ∈ T then val else 0) =
        (∑ T ∈ (Finset.univ : Finset (Fin r)).powerset.filter
          (fun T => ∀ i : Fin r, (S i).Nonempty → i ∈ T), (-1 : ℂ) ^ (r - T.card)) * val := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hpull]
    set U := Finset.univ.filter fun i : Fin r => (S i).Nonempty
    have hfilt_eq : (Finset.univ : Finset (Fin r)).powerset.filter
        (fun T => ∀ i : Fin r, (S i).Nonempty → i ∈ T) =
        (Finset.univ \ U).powerset.image (fun W => U ∪ W) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_image, U]
      constructor
      · intro h
        refine ⟨T \ U, Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
        rw [Finset.union_sdiff_of_subset]
        intro i hi; exact h i (Finset.mem_filter.mp hi).2
      · rintro ⟨W, _, rfl⟩ i hne
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hfilt_eq, Finset.sum_image]
    · have hcard_disj : ∀ W ∈ (Finset.univ \ U).powerset,
          r - (U ∪ W).card = (Finset.univ \ U).card - W.card := by
        intro W hW
        have hWsub := Finset.mem_powerset.mp hW
        have hdisj : Disjoint U W := Disjoint.mono_right hWsub disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset (Finset.subset_univ U),
            Finset.card_univ, Fintype.card_fin]
        have hUle : U.card ≤ r := by simpa using Finset.card_le_univ U
        omega
      rw [Finset.sum_congr rfl fun W hW => by rw [hcard_disj W hW]]
      have hbinom : (∑ W ∈ (Finset.univ \ U).powerset, (-1 : ℂ) ^ ((Finset.univ \ U).card - W.card)) =
          (1 + (-1 : ℂ)) ^ (Finset.univ \ U).card := by
        have h := Finset.prod_add (s := Finset.univ \ U) (f := fun _ => (1 : ℂ)) (g := fun _ => (-1 : ℂ))
        simp only [Finset.prod_const, one_pow, one_mul] at h
        rw [h]
        refine Finset.sum_congr rfl fun W hW => ?_
        have hWsub := Finset.mem_powerset.mp hW
        rw [Finset.card_sdiff_of_subset hWsub]
      rw [hbinom, add_neg_cancel]
      by_cases hUall : ∀ i : Fin r, (S i).Nonempty
      · have hempty : Finset.univ \ U = ∅ := by
          ext i; simp [U, hUall i]
        rw [if_pos hUall, hempty, Finset.card_empty, pow_zero, one_mul]
      · have hne : (Finset.univ \ U).Nonempty := by
          push Not at hUall
          obtain ⟨i, hi⟩ := hUall
          exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [U, hi]⟩⟩
        rw [if_neg hUall, zero_pow hne.card_pos.ne', zero_mul]
    · intro W₁ hW₁ W₂ hW₂ heq
      dsimp only at heq
      have h1 := Finset.mem_powerset.mp hW₁
      have h2 := Finset.mem_powerset.mp hW₂
      have hd1 : Disjoint U W₁ := Disjoint.mono_right h1 disjoint_sdiff_self_right
      have hd2 : Disjoint U W₂ := Disjoint.mono_right h2 disjoint_sdiff_self_right
      ext i
      constructor
      · intro hi
        have hu : i ∈ U ∪ W₂ := heq ▸ Finset.mem_union_right _ hi
        exact (Finset.mem_union.mp hu).resolve_left (Finset.disjoint_right.mp hd1 hi)
      · intro hi
        have hu : i ∈ U ∪ W₁ := heq.symm ▸ Finset.mem_union_right _ hi
        exact (Finset.mem_union.mp hu).resolve_left (Finset.disjoint_right.mp hd2 hi)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext S
  simp only [AllS, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_powerset]
  exact forall_and.symm

end MultiPrime

/-! ### Piece 3: Edge-subset expansion and connected components for injective d -/

def pairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (Finset.univ ×ˢ Finset.univ).filter fun e => e.1 < e.2

def eqv {r : ℕ} (G : Finset (Fin r × Fin r)) : Fin r → Fin r → Prop :=
  Relation.EqvGen fun i j => (i, j) ∈ G

noncomputable def comp {r : ℕ} (G : Finset (Fin r × Fin r)) (i : Fin r) : Finset (Fin r) := by
  classical exact Finset.univ.filter fun j => eqv G i j

noncomputable def comps {r : ℕ} (G : Finset (Fin r × Fin r)) : Finset (Finset (Fin r)) := by
  classical exact Finset.univ.image (comp G)

lemma eqv_equivalence {r : ℕ} (G : Finset (Fin r × Fin r)) : Equivalence (eqv G) :=
  Relation.EqvGen.is_equivalence _

lemma mem_comp_self {r : ℕ} (G : Finset (Fin r × Fin r)) (i : Fin r) : i ∈ comp G i := by
  classical
  simp [comp, (eqv_equivalence G).refl]

lemma comp_eq_of_eqv {r : ℕ} (G : Finset (Fin r × Fin r)) {i j : Fin r} (h : eqv G i j) :
    comp G i = comp G j := by
  classical
  ext k
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hik => (eqv_equivalence G).trans ((eqv_equivalence G).symm h) hik,
         fun hjk => (eqv_equivalence G).trans h hjk⟩

lemma comps_pairwiseDisjoint {r : ℕ} (G : Finset (Fin r × Fin r)) :
    (comps G : Set (Finset (Fin r))).PairwiseDisjoint id := by
  classical
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
  obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro k hk₁ hk₂
  have he1 : eqv G i₁ k := (Finset.mem_filter.mp hk₁).2
  have he2 : eqv G i₂ k := (Finset.mem_filter.mp hk₂).2
  have he12 : eqv G i₁ i₂ := (eqv_equivalence G).trans he1 ((eqv_equivalence G).symm he2)
  exact hne (comp_eq_of_eqv G he12)

lemma comps_biUnion {r : ℕ} (G : Finset (Fin r × Fin r)) :
    (comps G).biUnion id = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨comp G i, Finset.mem_image_of_mem _ (Finset.mem_univ i), mem_comp_self G i⟩

lemma const_on_comps_iff {r H : ℕ} (G : Finset (Fin r × Fin r)) (d : Fin r → Fin H) :
    (∀ e ∈ G, d e.1 = d e.2) ↔ ∀ i j : Fin r, eqv G i j → d i = d j := by
  constructor
  · intro h i j hij
    induction hij with
    | rel x y hxy => exact h (x, y) hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h e he
    exact h e.1 e.2 (Relation.EqvGen.rel e.1 e.2 he)

lemma sum_const_on_G_eChar {r H : ℕ} (G : Finset (Fin r × Fin r)) (α : Fin r → ℝ) :
    (∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter (fun d => ∀ e ∈ G, d e.1 = d e.2),
      eChar (∑ i : Fin r, ((d i).val : ℝ) * α i)) =
    ∏ C ∈ comps G, eSum H (∑ i ∈ C, α i) := by
  classical
  -- Bijection between {d | const on G} and (comps G -> range H)
  let Y := Fintype.piFinset (fun _ : comps G => Finset.range H)
  have hprod : (∏ C ∈ comps G, eSum H (∑ i ∈ C, α i)) =
      ∑ y ∈ Y, ∏ C : comps G, eChar ((y C : ℝ) * (∑ i ∈ C.val, α i)) := by
    rw [← Finset.prod_coe_sort (comps G) (fun C => eSum H (∑ i ∈ C, α i))]
    unfold eSum
    rw [Finset.prod_univ_sum]
  rw [hprod]
  symm
  let toD (y : comps G → ℕ) (hy : y ∈ Y) : Fin r → Fin H := fun i =>
    ⟨y ⟨comp G i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
      Finset.mem_range.mp (Fintype.mem_piFinset.mp hy _)⟩
  refine Finset.sum_bij (fun y hy => toD y hy) ?_ ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
    have hce : comp G e.1 = comp G e.2 := comp_eq_of_eqv G (Relation.EqvGen.rel e.1 e.2 he)
    apply Fin.ext
    dsimp only [toD]
    congr 1; exact Subtype.ext hce
  · intro y₁ hy₁ y₂ hy₂ heq
    funext ⟨C, hC⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    have := congrArg Fin.val (congrFun heq i)
    simpa [toD] using this
  · intro d hd
    have hconst := (const_on_comps_iff G d).mp (Finset.mem_filter.mp hd).2
    let y : comps G → ℕ := fun C =>
      (d (Classical.choose (Finset.mem_image.mp C.property))).val
    have hyY : y ∈ Y := by
      refine Fintype.mem_piFinset.mpr fun C => Finset.mem_range.mpr (d _).isLt
    refine ⟨y, hyY, ?_⟩
    funext i
    apply Fin.ext
    dsimp only [toD, y]
    set C : comps G := ⟨comp G i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    set j := Classical.choose (Finset.mem_image.mp C.property)
    have hj : comp G j = comp G i := (Classical.choose_spec (Finset.mem_image.mp C.property)).2
    have heji : eqv G j i := by
      have : i ∈ comp G j := hj.symm ▸ mem_comp_self G i
      exact (Finset.mem_filter.mp this).2
    exact congrArg Fin.val (hconst j i heji)
  · intro y hy
    rw [← eChar_sum]
    congr 1
    have hbi : (∑ i : Fin r, ((toD y hy i).val : ℝ) * α i) =
        ∑ C ∈ comps G, ∑ i ∈ C, ((toD y hy i).val : ℝ) * α i := by
      conv_lhs => rw [← comps_biUnion G]
      exact Finset.sum_biUnion (comps_pairwiseDisjoint G)
    rw [hbi, ← Finset.sum_attach (comps G)]
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hci : (⟨comp G i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : comps G) = C := by
      apply Subtype.ext
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp C.property
      have hi' : i ∈ comp G j := hj ▸ hi
      exact (comp_eq_of_eqv G ((eqv_equivalence G).symm (Finset.mem_filter.mp hi').2)).trans hj
    congr 1
    dsimp only [toD]
    rw [hci]

lemma sum_injective_eChar {r H : ℕ} (α : Fin r → ℝ) :
    (∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
      eChar (∑ i : Fin r, ((d i).val : ℝ) * α i)) =
    ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
      ∏ C ∈ comps G, eSum H (∑ i ∈ C, α i) := by
  classical
  have hind : ∀ d : Fin r → Fin H,
      (if Function.Injective d then (1 : ℂ) else 0) =
      ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card * (if ∀ e ∈ G, d e.1 = d e.2 then 1 else 0) := by
    intro d
    have hprod : (if Function.Injective d then (1 : ℂ) else 0) =
        ∏ e ∈ pairs r, (-(if d e.1 = d e.2 then (1 : ℂ) else 0) + 1) := by
      by_cases hinj : Function.Injective d
      · rw [if_pos hinj]
        symm
        refine Finset.prod_eq_one fun e he => ?_
        have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
        have hne : d e.1 ≠ d e.2 := fun h => hlt.ne (hinj h)
        simp [hne]
      · rw [if_neg hinj]
        symm
        have hex : ∃ i j : Fin r, i < j ∧ d i = d j := by
          unfold Function.Injective at hinj; push Not at hinj
          obtain ⟨i, j, hij, hne⟩ := hinj
          rcases lt_or_gt_of_ne hne with h | h
          · exact ⟨i, j, h, hij⟩
          · exact ⟨j, i, h, hij.symm⟩
        obtain ⟨i, j, hlt, heq⟩ := hex
        have hmem : (i, j) ∈ pairs r :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩
        exact Finset.prod_eq_zero hmem (by simp [heq])
    rw [hprod, Finset.prod_add]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    have hneg : ∀ e ∈ G, -(if d e.1 = d e.2 then (1 : ℂ) else 0) =
        (-1 : ℂ) * (if d e.1 = d e.2 then (1 : ℂ) else 0) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases hall : ∀ e ∈ G, d e.1 = d e.2
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun e he => by simp [hall e he]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨e, heG, hne⟩ := hall
      exact Finset.prod_eq_zero heG (by simp [hne])
  calc (∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
        eChar (∑ i : Fin r, ((d i).val : ℝ) * α i))
      = ∑ d : Fin r → Fin H, (if Function.Injective d then (1 : ℂ) else 0) *
          eChar (∑ i : Fin r, ((d i).val : ℝ) * α i) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    _ = ∑ d : Fin r → Fin H, ∑ G ∈ (pairs r).powerset,
          (-1 : ℂ) ^ G.card * ((if ∀ e ∈ G, d e.1 = d e.2 then (1 : ℂ) else 0) *
          eChar (∑ i : Fin r, ((d i).val : ℝ) * α i)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hind d, Finset.sum_mul]
        refine Finset.sum_congr rfl fun G _ => by ring
    _ = ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
          ∑ d : Fin r → Fin H, (if ∀ e ∈ G, d e.1 = d e.2 then (1 : ℂ) else 0) *
          eChar (∑ i : Fin r, ((d i).val : ℝ) * α i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => by rw [← Finset.mul_sum]
    _ = ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
          ∏ C ∈ comps G, eSum H (∑ i ∈ C, α i) := by
        refine Finset.sum_congr rfl fun G _ => ?_
        congr 1
        rw [← sum_const_on_G_eChar G α, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp


/-! ### Final Assembly: Combine Pieces 1-6 into the full Montgomery-Soundararajan bound -/

lemma powersetCard_sum_eq_injective_sum {r H : ℕ} (g : Finset ℕ → ℝ) :
    (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, g A =
      ∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
        g (Finset.univ.image fun i => (d i).val) := by
  classical
  have hmaps : ∀ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
      (Finset.univ.image fun i => (d i).val) ∈ (Finset.range H).powersetCard r := by
    intro d hd
    have hinj : Function.Injective d := (Finset.mem_filter.mp hd).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (d i).isLt
    · rw [Finset.card_image_of_injective _ (fun i j hij => hinj (Fin.ext hij)),
          Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
  set Fib := ((Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective).filter
    (fun d => (Finset.univ.image fun i => (d i).val) = A)
  have hval : (∑ d ∈ Fib, g (Finset.univ.image fun i => (d i).val)) = (Fib.card : ℝ) * g A := by
    rw [Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2]),
        Finset.sum_const, nsmul_eq_mul]
  rw [hval]
  congr 1
  -- Show Fib.card = r.factorial via bijection with (Fin r ≃ A)
  have hcard_eq : Fib.card = Fintype.card (Fin r ≃ A) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (e : Fin r ≃ A) _ =>
        fun i : Fin r => (⟨(e i).val, Finset.mem_range.mp (hAsub (e i).property)⟩ : Fin H)) ?_ ?_ ?_
    · intro e _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro i j hij
        exact e.injective (Subtype.ext (congrArg Fin.val hij))
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).property
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · intro e₁ _ e₂ _ heq
      ext i
      exact congrArg Fin.val (congrFun heq i)
    · intro d hd
      obtain ⟨hd1, hdim⟩ := Finset.mem_filter.mp hd
      have hinj : Function.Injective d := (Finset.mem_filter.mp hd1).2
      have hmemA : ∀ i : Fin r, (d i).val ∈ A := fun i =>
        hdim ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      let f : Fin r → A := fun i => ⟨(d i).val, hmemA i⟩
      have hf_inj : Function.Injective f := fun i j hij =>
        hinj (Fin.ext (congrArg Subtype.val hij))
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, by rw [Fintype.card_fin, Fintype.card_coe, hAcard]⟩
      refine ⟨Equiv.ofBijective f hf_bij, Finset.mem_univ _, ?_⟩
      funext i; apply Fin.ext; rfl
  have hperm : Fintype.card (Fin r ≃ A) = r.factorial := by
    have he : (Fin r ≃ A) ≃ Equiv.Perm (Fin r) :=
      Equiv.equivCongr (Equiv.refl (Fin r)) (Fintype.equivFinOfCardEq (by simp [hAcard]))
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast (hcard_eq.trans hperm).symm

lemma centered_P_main_bound {k H : ℕ} (hH : 1 ≤ H) (P0 : Finset ℕ) (hP0 : ∀ p ∈ P0, p.Prime) :
    let r := 2 * k
    let centeredP (A : Finset ℕ) : ℝ :=
      ∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * ∏ p ∈ P0, localFactor D p
    |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A| ≤
      ((2 : ℝ) ^ (r * r + r)) * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ)) := by
  classical
  intro r centeredP
  rw [powersetCard_sum_eq_injective_sum]
  -- Move to Complex norm
  have hnorm_eq : |∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
        centeredP (Finset.univ.image fun i => (d i).val)| =
      ‖∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
        (centeredP (Finset.univ.image fun i => (d i).val) : ℂ)‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  -- Rewrite centeredP as centered_P over Finset.univ : Finset P0
  have hcent_c : ∀ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
      (centeredP (Finset.univ.image fun i => (d i).val) : ℂ) =
      ∑ S ∈ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset P0).powerset.filter Finset.Nonempty),
        (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
        ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
          eChar (∑ i : Fin r, ((d i).val : ℝ) * angle (c i)) := by
    intro d hd
    have hinj : Function.Injective (fun i : Fin r => (d i).val) :=
      Fin.val_injective.comp (Finset.mem_filter.mp hd).2
    have h1 : (centeredP (Finset.univ.image fun i => (d i).val) : ℂ) =
        ∑ D ∈ (Finset.univ.image fun i => (d i).val).powerset,
          (-1 : ℂ) ^ ((Finset.univ.image fun i => (d i).val).card - D.card) *
          ∏ p ∈ (Finset.univ : Finset P0), (localFactor D p.val : ℂ) := by
      unfold centeredP
      push_cast
      refine Finset.sum_congr rfl fun D _ => ?_
      congr 1
      rw [Finset.univ_eq_attach, Finset.prod_attach P0 (fun p => (localFactor D p : ℂ))]
    rw [h1]
    exact centered_P_eq_char_sum hP0 Finset.univ (fun i => (d i).val) hinj
  rw [Finset.sum_congr rfl hcent_c]
  set SSet := Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset P0).powerset.filter Finset.Nonempty)
  -- Swap sum over d inside sum over S and c, then apply sum_injective_eChar!
  have hswap :
      (∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
        ∑ S ∈ SSet, (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            eChar (∑ i : Fin r, ((d i).val : ℝ) * angle (c i))) =
      ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
        ∑ S ∈ SSet, (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ S ∈ SSet,
        (∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
          (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            eChar (∑ i : Fin r, ((d i).val : ℝ) * angle (c i))) =
        ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
          ((∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))) := by
      intro S _
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsub : (∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
          ∑ d ∈ (Finset.univ : Finset (Fin r → Fin H)).filter Function.Injective,
            eChar (∑ i : Fin r, ((d i).val : ℝ) * angle (c i))) =
          ∑ G ∈ (pairs r).powerset, (-1 : ℂ) ^ G.card *
            ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
              ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i)) := by
        simp_rw [sum_injective_eChar]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun G _ => (Finset.mul_sum _ _ _).symm
      rw [hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  -- Bound each G in (pairs r).powerset by 2^r * H^k * prod_{p in P0} (1 + 3^r / p)
  have hG_bound : ∀ G ∈ (pairs r).powerset,
      ‖(-1 : ℂ) ^ G.card *
        ∑ S ∈ SSet, (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖ ≤
      (2 : ℝ) ^ r * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ)) := by
    intro G _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_le _ _).trans ?_
    set M1 := (comps G).filter fun C => C.card = 1
    set M2 := (comps G).filter fun C => 2 ≤ C.card
    set N1 := (Finset.univ : Finset (Fin r)).filter fun i => (comp G i).card = 1
    -- Show N1.card + 2 * M2.card <= r = 2 * k
    have hM1_eq : M1.card = N1.card := by
      symm
      refine Finset.card_bij (fun i _ => comp G i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
          (Finset.mem_filter.mp hi).2⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : (comp G i₁).card = 1 := (Finset.mem_filter.mp hi₁).2
        have hmem1 : i₁ ∈ comp G i₁ := mem_comp_self G i₁
        have hmem2 : i₂ ∈ comp G i₁ := heq ▸ mem_comp_self G i₂
        exact (Finset.card_le_one.mp h1.le) _ hmem1 _ hmem2
      · intro C hC
        obtain ⟨hCimg, hCcard⟩ := Finset.mem_filter.mp hC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCimg
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCcard⟩, rfl⟩
    have hcomps_split : comps G = M1 ∪ M2 := by
      ext C
      simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
        have hpos : 1 ≤ (comp G i).card := Finset.card_pos.mpr ⟨i, mem_comp_self G i⟩
        rcases eq_or_lt_of_le hpos with h1 | hgt
        · left; exact ⟨hC, h1.symm⟩
        · right; exact ⟨hC, by omega⟩
      · rintro (⟨hC, _⟩ | ⟨hC, _⟩) <;> exact hC
    have hM_disj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro C h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hcount : N1.card + 2 * M2.card ≤ r := by
      have htot : ∑ C ∈ comps G, C.card = r := by
        have h1 := Finset.card_biUnion (comps_pairwiseDisjoint G)
        rw [comps_biUnion G, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.symm
      rw [hcomps_split, Finset.sum_union hM_disj] at htot
      have h1 : ∑ C ∈ M1, C.card = M1.card := by
        rw [Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2,
            Finset.sum_const, smul_eq_mul, mul_one]
      have h2 : 2 * M2.card ≤ ∑ C ∈ M2, C.card := by
        calc 2 * M2.card = ∑ _C ∈ M2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ M2, C.card := Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2
      omega
    -- Bound each S term in SSet!
    have hS_bound : ∀ S ∈ SSet,
        ‖(∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
          ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
            ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖ ≤
        ((2 : ℝ) ^ r * (H : ℝ) ^ k) *
          ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
           ((∏ p ∈ (Finset.univ.biUnion S), p.val : ℕ) : ℝ)) := by
      intro S hS
      have hSne : ∀ i : Fin r, (S i).Nonempty := fun i =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hS i)).2
      set P_used := Finset.univ.biUnion S
      by_cases hdeg : ∀ p ∈ P_used, 2 ≤ (Finset.univ.filter fun i : Fin r => p ∈ S i).card
      · -- Case 1: every prime in P_used divides >= 2 of S i -> apply mv_lemma1!
        rw [norm_mul, norm_prod]
        have hcoeff_norm : (∏ i : Fin r, ‖∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))‖) =
            ∏ i : Fin r, ∏ p ∈ S i, (1 / ((p.val : ℝ) - 1)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [norm_prod]
          refine Finset.prod_congr rfl fun p _ => ?_
          have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
          rw [norm_div, norm_neg, norm_one]
          have hsub : ((p.val : ℂ) - 1) = (((p.val : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        rw [hcoeff_norm]
        -- Bound inner sum over c in NZZeroSum univ S
        let Gfunc (i : Fin r) (u : P0 → ℕ) : ℝ := if i ∈ N1 then FBound H (angle u) else 1
        have hGfunc_nn : ∀ i u, 0 ≤ Gfunc i u := fun i u => by
          unfold Gfunc; split_ifs; exact FBound_nonneg H _; norm_num
        have hinner_norm : ‖∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
              ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖ ≤
            (H : ℝ) ^ M2.card * ∑ c ∈ ZeroSum P_used S, ∏ i : Fin r, Gfunc i (c i) := by
          refine (norm_sum_le _ _).trans ?_
          have hterm_le : ∀ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
              ‖∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖ ≤
              (H : ℝ) ^ M2.card * ∏ i : Fin r, Gfunc i (c i) := by
            intro c hc
            have hcbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hc).1
            rw [norm_prod, hcomps_split, Finset.prod_union hM_disj, mul_comm]
            refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            · calc (∏ C ∈ M2, ‖eSum H (∑ i ∈ C, angle (c i))‖)
                  ≤ ∏ _C ∈ M2, (H : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                    (fun C _ => norm_eSum_le_card H _)
                _ = (H : ℝ) ^ M2.card := Finset.prod_const _
            · -- M1 product equals prod_{i in N1} ‖eSum H (angle (c i))‖ <= prod_i Gfunc i (c i)
              have hprod_Gfunc : (∏ i : Fin r, Gfunc i (c i)) = ∏ i ∈ N1, FBound H (angle (c i)) := by
                unfold Gfunc; rw [Finset.prod_ite_mem, Finset.univ_inter]
              rw [hprod_Gfunc]
              have hM1_prod : (∏ C ∈ M1, ‖eSum H (∑ i ∈ C, angle (c i))‖) =
                  ∏ i ∈ N1, ‖eSum H (angle (c i))‖ := by
                symm
                refine Finset.prod_bij (fun i _ => comp G i) ?_ ?_ ?_ ?_
                · intro i hi
                  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
                    (Finset.mem_filter.mp hi).2⟩
                · intro i₁ hi₁ i₂ hi₂ heq
                  have h1 := (Finset.mem_filter.mp hi₁).2
                  exact (Finset.card_le_one.mp h1.le) _ (mem_comp_self G i₁) _ (heq ▸ mem_comp_self G i₂)
                · intro C hC
                  obtain ⟨hCimg, hCcard⟩ := Finset.mem_filter.mp hC
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hCimg
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCcard⟩, rfl⟩
                · intro i hi
                  have h1 : (comp G i).card = 1 := (Finset.mem_filter.mp hi).2
                  have hsing : comp G i = {i} :=
                    Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_comp_self G i, fun j hj =>
                      (Finset.card_le_one.mp h1.le) _ hj _ (mem_comp_self G i)⟩
                  rw [hsing, Finset.sum_singleton]
              rw [hM1_prod]
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
              have hfr : Int.fract (angle (c i)) ≠ 0 := by
                refine angle_fract_ne_zero_of_nz hP0 (hSne i) (fun p hp => ?_) (fun p hp => ?_)
                · have hm := Fintype.mem_piFinset.mp (hcbox i) p
                  exact Finset.mem_Ico.mp (by simpa [hp] using hm)
                · have hm := Fintype.mem_piFinset.mp (hcbox i) p
                  exact Finset.mem_singleton.mp (by simpa [hp] using hm)
              exact norm_eSum_le_FBound H (angle (c i)) hfr
          have hsub_zs : NZZeroSum (Finset.univ : Finset P0) S ⊆ ZeroSum P_used S := by
            intro c hc
            obtain ⟨hcbox, hcdiv⟩ := Finset.mem_filter.mp hc
            have hc' := Fintype.mem_piFinset.mp hcbox
            refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun p => ?_,
              fun p _ => hcdiv p (Finset.mem_univ p)⟩
            have hm := Fintype.mem_piFinset.mp (hc' i) p
            by_cases hpSi : p ∈ S i
            · simp only [hpSi, ↓reduceIte, Finset.mem_Ico, Finset.mem_range] at hm ⊢; exact hm.2
            · simp only [hpSi, ↓reduceIte] at hm ⊢; exact hm
          calc (∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S, ‖∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖)
              ≤ ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S, (H : ℝ) ^ M2.card * ∏ i : Fin r, Gfunc i (c i) :=
                Finset.sum_le_sum hterm_le
            _ = (H : ℝ) ^ M2.card * ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S, ∏ i : Fin r, Gfunc i (c i) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (H : ℝ) ^ M2.card * ∑ c ∈ ZeroSum P_used S, ∏ i : Fin r, Gfunc i (c i) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_zs
                  (fun c _ _ => Finset.prod_nonneg fun i _ => hGfunc_nn i _)) (by positivity)
        -- Apply mv_lemma1!
        have hSsub : ∀ i : Fin r, S i ⊆ P_used := fun i =>
          Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
        have hmv := mv_lemma1 hP0 P_used S Gfunc hSsub hdeg hGfunc_nn
        -- Bound each factor sqrt(q_i * sum_{Box (S i)} Gfunc^2)
        have hfac_mv : ∀ i : Fin r,
            Real.sqrt (((∏ p ∈ S i, p.val : ℕ) : ℝ) * ∑ u ∈ Box (S i), (Gfunc i u) ^ 2) ≤
            (if i ∈ N1 then 2 * Real.sqrt (H : ℝ) else 1) * ((∏ p ∈ S i, p.val : ℕ) : ℝ) := by
          intro i
          set qi := ∏ p ∈ S i, p.val
          by_cases hiN1 : i ∈ N1
          · rw [if_pos hiN1]
            have hsum_eq : (∑ u ∈ Box (S i), (Gfunc i u) ^ 2) = ∑ u ∈ Box (S i), (FBound H (angle u)) ^ 2 :=
              Finset.sum_congr rfl fun u _ => by simp [Gfunc, hiN1]
            rw [hsum_eq]
            have hL2 := sum_Box_FBound_sq_le hP0 (S i) H hH
            have hle : (qi : ℝ) * ∑ u ∈ Box (S i), (FBound H (angle u)) ^ 2 ≤
                (2 * Real.sqrt (H : ℝ) * (qi : ℝ)) ^ 2 := by
              have hsq : (2 * Real.sqrt (H : ℝ) * (qi : ℝ)) ^ 2 = (qi : ℝ) * (4 * (qi : ℝ) * (H : ℝ)) := by
                rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (H : ℝ))]; ring
              rw [hsq]
              exact mul_le_mul_of_nonneg_left hL2 (by positivity)
            exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (by positivity)])
          · rw [if_neg hiN1, one_mul]
            have hsum_eq : (∑ u ∈ Box (S i), (Gfunc i u) ^ 2) = (qi : ℝ) := by
              have h1 : ∀ u ∈ Box (S i), (Gfunc i u) ^ 2 = 1 := fun u _ => by simp [Gfunc, hiN1]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, card_Box, nsmul_eq_mul, mul_one]
            rw [hsum_eq, ← sq, Real.sqrt_sq (by positivity)]
        have hprod_mv :
            (∏ i : Fin r, Real.sqrt (((∏ p ∈ S i, p.val : ℕ) : ℝ) * ∑ u ∈ Box (S i), (Gfunc i u) ^ 2)) ≤
            (2 : ℝ) ^ N1.card * (Real.sqrt (H : ℝ)) ^ N1.card * ∏ i : Fin r, ((∏ p ∈ S i, p.val : ℕ) : ℝ) := by
          have h1 := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
            (fun i _ => Real.sqrt_nonneg _) (fun i _ => hfac_mv i)
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
              mul_pow] at h1
          exact h1
        have h2pow : (2 : ℝ) ^ N1.card ≤ (2 : ℝ) ^ r := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          simpa using Finset.card_le_univ N1
        have hHpow : (H : ℝ) ^ M2.card * (Real.sqrt (H : ℝ)) ^ N1.card ≤ (H : ℝ) ^ k := by
          have hH1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hH)
          have hHsq : (H : ℝ) ^ M2.card = (Real.sqrt (H : ℝ)) ^ (2 * M2.card) := by
            rw [pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (H : ℝ))]
          have hHk : (H : ℝ) ^ k = (Real.sqrt (H : ℝ)) ^ r := by
            show (H : ℝ) ^ k = (Real.sqrt (H : ℝ)) ^ (2 * k)
            rw [pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (H : ℝ))]
          rw [hHsq, hHk, ← pow_add, add_comm]
          exact pow_le_pow_right₀ hH1 hcount
        have hcombine :
            (∏ i : Fin r, ∏ p ∈ S i, (1 / ((p.val : ℝ) - 1))) *
              ((H : ℝ) ^ M2.card * ((1 / ((∏ p ∈ P_used, p.val : ℕ) : ℝ)) *
              ((2 : ℝ) ^ N1.card * (Real.sqrt (H : ℝ)) ^ N1.card *
                ∏ i : Fin r, ((∏ p ∈ S i, p.val : ℕ) : ℝ)))) ≤
            ((2 : ℝ) ^ r * (H : ℝ) ^ k) *
              ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
               ((∏ p ∈ P_used, p.val : ℕ) : ℝ)) := by
          have hprod_merge : (∏ i : Fin r, ∏ p ∈ S i, (1 / ((p.val : ℝ) - 1))) *
              (∏ i : Fin r, ((∏ p ∈ S i, p.val : ℕ) : ℝ)) =
              ∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun p _ => by ring
          have hrearr :
              (∏ i : Fin r, ∏ p ∈ S i, (1 / ((p.val : ℝ) - 1))) *
                ((H : ℝ) ^ M2.card * ((1 / ((∏ p ∈ P_used, p.val : ℕ) : ℝ)) *
                ((2 : ℝ) ^ N1.card * (Real.sqrt (H : ℝ)) ^ N1.card *
                  ∏ i : Fin r, ((∏ p ∈ S i, p.val : ℕ) : ℝ)))) =
              ((2 : ℝ) ^ N1.card * ((H : ℝ) ^ M2.card * (Real.sqrt (H : ℝ)) ^ N1.card)) *
                ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
                 ((∏ p ∈ P_used, p.val : ℕ) : ℝ)) := by
            rw [← hprod_merge]; ring
          rw [hrearr]
          have hnn_rhs : 0 ≤ (∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
              ((∏ p ∈ P_used, p.val : ℕ) : ℝ) := by
            refine div_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => ?_) (by positivity)
            have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
            exact div_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h2pow hHpow (by positivity) (by positivity)) hnn_rhs
        have hcoeff_nn : 0 ≤ ∏ i : Fin r, ∏ p ∈ S i, (1 / ((p.val : ℝ) - 1)) := by
          refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => ?_
          have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
          exact div_nonneg (by norm_num) (by linarith)
        have hstep1 := hinner_norm.trans (mul_le_mul_of_nonneg_left
          (hmv.trans (mul_le_mul_of_nonneg_left hprod_mv (by positivity))) (by positivity))
        exact (mul_le_mul_of_nonneg_left hstep1 hcoeff_nn).trans hcombine
      · -- Case 2: some p in P_used divides only ONE S i -> NZZeroSum is empty -> LHS = 0!
        push Not at hdeg
        obtain ⟨p, hp_used, hp_lt2⟩ := hdeg
        obtain ⟨i0, _, hpi0⟩ := Finset.mem_biUnion.mp hp_used
        have hempty : NZZeroSum (Finset.univ : Finset P0) S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          obtain ⟨hcbox, hcdiv⟩ := Finset.mem_filter.mp hc
          have hpdvd := hcdiv p (Finset.mem_univ p)
          have huniq : ∀ i : Fin r, i ≠ i0 → p ∉ S i := by
            intro i hne hpi
            have hcard_ge : 2 ≤ (Finset.univ.filter fun j : Fin r => p ∈ S j).card := by
              have hsub : ({i0, i} : Finset (Fin r)) ⊆ Finset.univ.filter fun j : Fin r => p ∈ S j := by
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi0⟩
                · rw [Finset.mem_singleton.mp hj']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩
              calc 2 = ({i0, i} : Finset (Fin r)).card := (Finset.card_pair hne.symm).symm
                _ ≤ _ := Finset.card_le_card hsub
            omega
          have hsum_eq : (∑ i : Fin r, c i p) = c i0 p := by
            refine Finset.sum_eq_single i0 (fun i _ hne => ?_) (fun h => absurd (Finset.mem_univ i0) h)
            have hm := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hcbox i) p
            exact Finset.mem_singleton.mp (by simpa [huniq i hne] using hm)
          rw [hsum_eq] at hpdvd
          have hm0 := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hcbox i0) p
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (by simpa [hpi0] using hm0)
          exact absurd (Nat.le_of_dvd (by omega) hpdvd) (by omega)
        rw [hempty, Finset.sum_empty, mul_zero, norm_zero]
        refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
        refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => ?_
        have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
        exact div_nonneg (by linarith) (by linarith)
    -- Sum over S in SSet <= sum over all S in piFinset (univ.powerset) -> prime_assignment_sum_le!
    have hSSet_sub : SSet ⊆ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset P0).powerset) := by
      intro S hS
      refine Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hS i)).1
    calc (∑ S ∈ SSet, ‖(∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
            ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S,
              ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖)
        ≤ ∑ S ∈ SSet, ((2 : ℝ) ^ r * (H : ℝ) ^ k) *
            ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
             ((∏ p ∈ (Finset.univ.biUnion S), p.val : ℕ) : ℝ)) := Finset.sum_le_sum hS_bound
      _ = ((2 : ℝ) ^ r * (H : ℝ) ^ k) * ∑ S ∈ SSet,
            ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
             ((∏ p ∈ (Finset.univ.biUnion S), p.val : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ r * (H : ℝ) ^ k) * ∑ S ∈ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset P0).powerset),
            ((∏ i : Fin r, ∏ p ∈ S i, ((p.val : ℝ) / ((p.val : ℝ) - 1))) /
             ((∏ p ∈ (Finset.univ.biUnion S), p.val : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hSSet_sub fun S _ _ => ?_) (by positivity)
          refine div_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => ?_) (by positivity)
          have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast (hP0 p.val p.property).two_le
          exact div_nonneg (by linarith) (by linarith)
      _ ≤ ((2 : ℝ) ^ r * (H : ℝ) ^ k) * ∏ p ∈ (Finset.univ : Finset P0), (1 + (3 : ℝ) ^ r / (p.val : ℝ)) :=
          mul_le_mul_of_nonneg_left (prime_assignment_sum_le hP0 Finset.univ) (by positivity)
      _ = (2 : ℝ) ^ r * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ)) := by
          rw [Finset.univ_eq_attach, Finset.prod_attach P0 (fun p => (1 + (3 : ℝ) ^ r / (p : ℝ)))]
  -- Sum hG_bound over G in (pairs r).powerset
  refine (norm_sum_le _ _).trans ?_
  calc (∑ G ∈ (pairs r).powerset,
          ‖(-1 : ℂ) ^ G.card * ∑ S ∈ SSet, (∏ i : Fin r, ∏ p ∈ S i, ((-1 : ℂ) / ((p.val : ℂ) - 1))) *
            ∑ c ∈ NZZeroSum (Finset.univ : Finset P0) S, ∏ C ∈ comps G, eSum H (∑ i ∈ C, angle (c i))‖)
      ≤ ∑ _G ∈ (pairs r).powerset, ((2 : ℝ) ^ r * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ))) :=
        Finset.sum_le_sum hG_bound
    _ = ((pairs r).powerset.card : ℝ) * ((2 : ℝ) ^ r * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ (r * r)) * ((2 : ℝ) ^ r * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun p _ => by positivity))
        rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc (pairs r).card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = r * r := by simp
    _ = ((2 : ℝ) ^ (r * r + r)) * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ)) := by
        rw [pow_add]; ring

lemma log_pow_eventually_le_self (C : ℝ) (M : ℕ) :
    ∀ᶠ t : ℕ in Filter.atTop, C * (Real.log (t : ℝ) + 1) ^ M ≤ (t : ℝ) := by
  have hexp : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hlo := isLittleO_log_rpow_atTop hexp
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / ((M : ℝ) + 1))) Filter.atTop (nhds 0) :=
    hlo.tendsto_div_nhds_zero
  have h1 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / ((M : ℝ) + 1))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hexp)
  have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 1) / x ^ (1 / ((M : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have := h0.add h1
    simp only [add_zero] at this
    exact this.congr fun x => by ring
  have hprod : Filter.Tendsto (fun x : ℝ =>
      C * (((Real.log x + 1) / x ^ (1 / ((M : ℝ) + 1))) ^ M * (1 / x ^ (1 / ((M : ℝ) + 1)))))
      Filter.atTop (nhds 0) := by
    have := ((hsum.pow M).mul h1).const_mul C
    simpa only [mul_zero] using this
  have hev_r : ∀ᶠ x : ℝ in Filter.atTop, C * (Real.log x + 1) ^ M ≤ x := by
    filter_upwards [hprod.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hpow_eq : (x ^ (1 / ((M : ℝ) + 1))) ^ M * x ^ (1 / ((M : ℝ) + 1)) = x := by
      rw [← Real.rpow_natCast (x ^ (1 / ((M : ℝ) + 1))) M,
          ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
      have hsum1 : 1 / ((M : ℝ) + 1) * (M : ℝ) + 1 / ((M : ℝ) + 1) = 1 := by
        field_simp
      rw [hsum1, Real.rpow_one]
    have hdiv_eq :
        C * (((Real.log x + 1) / x ^ (1 / ((M : ℝ) + 1))) ^ M * (1 / x ^ (1 / ((M : ℝ) + 1)))) =
        C * (Real.log x + 1) ^ M / x := by
      rw [div_pow, mul_one_div, div_div, hpow_eq]; ring
    rw [hdiv_eq] at hx
    exact (div_le_one hxpos).mp hx.le
  exact tendsto_natCast_atTop_atTop.eventually hev_r

lemma solve_H1 : OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1.H1
  intro k hk
  set r := 2 * k
  -- Choose natural exponent M big enough for both tail and main logarithmic products
  set A_main : ℕ := 3 ^ r
  set M : ℕ := 2 * A_main + 4 * r + 1
  -- Constant C_k depending only on k
  set C_scale : ℝ := (8 * ((r + 1 : ℕ) : ℝ)) ^ M
  set C_tail : ℝ := ((r.factorial : ℝ) * (2 : ℝ) ^ r * (4 * (r : ℝ) ^ 2)) *
    (Real.exp 5) ^ r * C_scale
  set C_main : ℝ := (2 : ℝ) ^ (r * r + r) * Real.exp (5 * (A_main : ℝ) / 2) * C_scale
  set C_tot : ℝ := C_tail + C_main
  filter_upwards [log_pow_eventually_le_self C_tot M,
    Filter.eventually_ge_atTop (max (2 * r + 2) 2)] with t ht_log ht_ge
  dsimp only
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht_ge
  have ht2r : 2 * r + 2 ≤ t := (le_max_left _ _).trans ht_ge
  set H := t ^ 4
  set y := H ^ (r + 1)
  have hH_ge_t : t ≤ H := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hH1 : 1 ≤ H := by omega
  have hH2 : 2 ≤ H := by omega
  have hHy : H ≤ y := by
    calc H = H ^ 1 := (pow_one H).symm
      _ ≤ H ^ (r + 1) := Nat.pow_le_pow_right hH1 (by omega)
  have hy2 : 2 ≤ y := hH2.trans hHy
  have hry : 2 * r ≤ y := by omega
  set P0 := (Finset.range (y + 1)).filter Nat.Prime
  have hP0 : ∀ p ∈ P0, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let series (D : Finset ℕ) : ℝ := ∏' p : Nat.Primes, localFactor D p.val
  let finProd (D : Finset ℕ) : ℝ := ∏ p ∈ P0, localFactor D p
  let centered (A : Finset ℕ) : ℝ := ∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * series D
  let centeredP (A : Finset ℕ) : ℝ := ∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * finProd D
  -- Relate Nat.log 2 y + 1 to (Real.log t + 1)
  have hlog2_y : (Nat.log 2 y : ℝ) + 1 ≤ (8 * ((r + 1 : ℕ) : ℝ)) * (Real.log (t : ℝ) + 1) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 y) ≤ (y : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : y ≠ 0)
    have hy_eq : (y : ℝ) = (t : ℝ) ^ (4 * (r + 1)) := by
      dsimp only [y, H]; push_cast; rw [← pow_mul]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 y)) (hy_eq ▸ hpow)
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
    have h1 : (Nat.log 2 y : ℝ) ≤ (8 * ((r + 1 : ℕ) : ℝ)) * Real.log (t : ℝ) := by
      have hmul : (Nat.log 2 y : ℝ) * (1 / 2) ≤ (Nat.log 2 y : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
      have hr : ((4 * (r + 1) : ℕ) : ℝ) * Real.log (t : ℝ) =
          4 * ((r + 1 : ℕ) : ℝ) * Real.log (t : ℝ) := by push_cast; ring
      linarith
    have h2 : (1 : ℝ) ≤ 8 * ((r + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
      linarith
    nlinarith
  have hlog2_ge1 : (1 : ℝ) ≤ (Nat.log 2 y : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 y)]
  -- Bound finProd D for any D with D.card <= r
  have hfinProd_le : ∀ D : Finset ℕ, D.card ≤ r →
      finProd D ≤ (∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r := by
    intro D hDr
    have hfac : ∀ p ∈ P0, localFactor D p ≤ (1 + (2 : ℝ) / (p : ℝ)) ^ r := by
      intro p hp
      have hprime := hP0 p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      unfold localFactor
      have hden_pos : 0 < (1 - 1 / (p : ℝ)) ^ D.card := pow_pos (by
        rw [sub_pos, div_lt_one hp_pos]; linarith) _
      have hnum_le : 1 - ((D.image fun j => j % p).card : ℝ) / (p : ℝ) ≤ 1 := by
        have : 0 ≤ ((D.image fun j => j % p).card : ℝ) / (p : ℝ) := by positivity
        linarith
      have hinv : (1 - 1 / (p : ℝ))⁻¹ ≤ 1 + (2 : ℝ) / (p : ℝ) := by
        have h1 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
        rw [h1, inv_div, div_le_iff₀ (by linarith)]
        have h2 : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by field_simp; ring
        have h3 : 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hp_ge2
        linarith
      calc (1 - ((D.image fun j => j % p).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ D.card
          ≤ 1 / (1 - 1 / (p : ℝ)) ^ D.card := div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = ((1 - 1 / (p : ℝ))⁻¹) ^ D.card := by rw [one_div, inv_pow]
        _ ≤ (1 + (2 : ℝ) / (p : ℝ)) ^ D.card := pow_le_pow_left₀
            (inv_nonneg.mpr (by rw [sub_nonneg]; exact (div_le_one hp_pos).mpr (by linarith))) hinv _
        _ ≤ (1 + (2 : ℝ) / (p : ℝ)) ^ r := pow_le_pow_right₀ (by
            have : (0 : ℝ) ≤ 2 / (p : ℝ) := by positivity
            linarith) hDr
    have hlocal_nn : ∀ p ∈ P0, 0 ≤ localFactor D p := by
      intro p hp
      have hprime := hP0 p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
      unfold localFactor
      refine div_nonneg ?_ (pow_nonneg (by rw [sub_nonneg]; exact (div_le_one hp_pos).mpr hp_gt1.le) _)
      have hcard_le : (D.image fun j => j % p).card ≤ p := by
        calc (D.image fun j => j % p).card
            ≤ (Finset.range p).card := Finset.card_le_card fun x hx => by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_range.mpr (Nat.mod_lt j hprime.pos)
          _ = p := Finset.card_range p
      have : ((D.image fun j => j % p).card : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
      linarith
    calc finProd D ≤ ∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ)) ^ r :=
          Finset.prod_le_prod hlocal_nn hfac
      _ = (∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r := Finset.prod_pow P0 r _
  -- Bound |centered A - centeredP A| for every A in (range H).powersetCard r
  have htail_A : ∀ A ∈ (Finset.range H).powersetCard r,
      |centered A - centeredP A| ≤
        (2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ))) := by
    intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hdiff : centered A - centeredP A =
        ∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * (series D - finProd D) := by
      unfold centered centeredP
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hdiff]
    calc |∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * (series D - finProd D)|
        ≤ ∑ D ∈ A.powerset, |(-1 : ℝ) ^ (A.card - D.card) * (series D - finProd D)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ D ∈ A.powerset, |series D - finProd D| := by
          refine Finset.sum_congr rfl fun D _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _D ∈ A.powerset, ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ))) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hDA : D ⊆ A := Finset.mem_powerset.mp hD
          have hDcard : D.card ≤ r := hAcard ▸ Finset.card_le_card hDA
          have hDsq : 4 * (D.card : ℝ) ^ 2 / (y : ℝ) ≤ 1 := by
            have hy_ge : 4 * (r : ℝ) ^ 2 ≤ (y : ℝ) := by
              have h1 : 4 * r ^ 2 ≤ H := by
                have ht2r' : 2 * r ≤ t := by omega
                have hsq1 : (2 * r) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht2r' 2
                have hsq2 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
                have : 4 * r ^ 2 = (2 * r) ^ 2 := by ring
                omega
              exact_mod_cast h1.trans hHy
            have hDc : (D.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hDcard
            rw [div_le_one (by positivity)]
            nlinarith
          have htr := tprod_localFactor_truncation (hDA.trans hAsub) hHy (by omega) (by omega) hDsq
          have hfp_le := hfinProd_le D hDcard
          have hsq_le : 4 * (D.card : ℝ) ^ 2 / (y : ℝ) ≤ 4 * (r : ℝ) ^ 2 / (y : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : (D.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hDcard
            nlinarith
          exact htr.trans (mul_le_mul hfp_le hsq_le (by positivity) (by positivity))
      _ = (2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ))) := by
          rw [Finset.sum_const, Finset.card_powerset, hAcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- Bound total tail error
  have hsets_card : (((Finset.range H).powersetCard r).card : ℝ) ≤ (H : ℝ) ^ r := by
    rw [Finset.card_powersetCard, Finset.card_range]
    have h1 : ((Nat.choose H r : ℕ) : ℝ) ≤ (H : ℝ) ^ r / (r.factorial : ℝ) :=
      Nat.choose_le_pow_div r H
    exact h1.trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  have htail_total :
      |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A -
       (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A| ≤
      C_tail * (Real.log (t : ℝ) + 1) ^ M := by
    have hprod2 := prod_one_add_div_prime_le y hy2 2 (by norm_num)
    have hpow2 : (∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r ≤
        (Real.exp 5) ^ r * ((Nat.log 2 y : ℝ) + 1) ^ (4 * r) := by
      have h1 : Real.exp (5 * (2 : ℝ) / 2) = Real.exp 5 := by norm_num
      have h2 : ((Nat.log 2 y : ℝ) + 1) ^ (2 * (2 : ℝ)) = ((Nat.log 2 y : ℝ) + 1) ^ (4 : ℕ) := by
        rw [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1, h2] at hprod2
      calc (∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r
          ≤ (Real.exp 5 * ((Nat.log 2 y : ℝ) + 1) ^ 4) ^ r :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun p _ => by positivity) hprod2 r
        _ = (Real.exp 5) ^ r * ((Nat.log 2 y : ℝ) + 1) ^ (4 * r) := by rw [mul_pow, ← pow_mul]
    have hpow_M : ((Nat.log 2 y : ℝ) + 1) ^ (4 * r) ≤ C_scale * (Real.log (t : ℝ) + 1) ^ M := by
      calc ((Nat.log 2 y : ℝ) + 1) ^ (4 * r)
          ≤ ((Nat.log 2 y : ℝ) + 1) ^ M := pow_le_pow_right₀ hlog2_ge1 (by omega)
        _ ≤ ((8 * ((r + 1 : ℕ) : ℝ)) * (Real.log (t : ℝ) + 1)) ^ M :=
            pow_le_pow_left₀ (by positivity) hlog2_y M
        _ = C_scale * (Real.log (t : ℝ) + 1) ^ M := mul_pow _ _ M
    have hHy_div : (H : ℝ) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ)) ≤ 4 * (r : ℝ) ^ 2 := by
      have hy_eq : (y : ℝ) = (H : ℝ) ^ r * (H : ℝ) := by
        dsimp only [y]; push_cast; rw [pow_succ]
      rw [hy_eq]
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hHr_ne : (H : ℝ) ^ r ≠ 0 := by positivity
      rw [show (H : ℝ) ^ r * (4 * (r : ℝ) ^ 2 / ((H : ℝ) ^ r * (H : ℝ))) = 4 * (r : ℝ) ^ 2 / (H : ℝ) by
        field_simp [hHr_ne, hH_pos.ne']]
      exact div_le_self (by positivity) (by exact_mod_cast hH1)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ))]
    calc (r.factorial : ℝ) * |∑ A ∈ (Finset.range H).powersetCard r, (centered A - centeredP A)|
        ≤ (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, |centered A - centeredP A| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (r.factorial : ℝ) * ∑ _A ∈ (Finset.range H).powersetCard r,
            ((2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum htail_A) (by positivity)
      _ = (r.factorial : ℝ) * (((Finset.range H).powersetCard r).card : ℝ) *
            ((2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (r.factorial : ℝ) * (H : ℝ) ^ r *
            ((2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ)))) := by
          have hnn : 0 ≤ (2 : ℝ) ^ r * ((∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ))) :=
            mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (Finset.prod_nonneg fun p _ => by positivity) _) (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsets_card (by positivity)) hnn
      _ = (r.factorial : ℝ) * (2 : ℝ) ^ r * ((H : ℝ) ^ r * (4 * (r : ℝ) ^ 2 / (y : ℝ))) *
            (∏ p ∈ P0, (1 + (2 : ℝ) / (p : ℝ))) ^ r := by ring
      _ ≤ (r.factorial : ℝ) * (2 : ℝ) ^ r * (4 * (r : ℝ) ^ 2) *
            ((Real.exp 5) ^ r * (C_scale * (Real.log (t : ℝ) + 1) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hHy_div (by positivity))
            (hpow2.trans (mul_le_mul_of_nonneg_left hpow_M (by positivity)))
            (pow_nonneg (Finset.prod_nonneg fun p _ => by positivity) _) (by positivity)
      _ = C_tail * (Real.log (t : ℝ) + 1) ^ M := by dsimp only [C_tail]; ring
  -- Bound main term via centered_P_main_bound + prod_one_add_div_prime_le!
  have hmain_total :
      |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A| ≤
      C_main * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M := by
    have hm := centered_P_main_bound (k := k) hH1 P0 hP0
    have hprodA := prod_one_add_div_prime_le y hy2 (A_main : ℝ) (by positivity)
    have hA_eq : (A_main : ℝ) = (3 : ℝ) ^ r := by dsimp only [A_main]; push_cast; rfl
    have hpowA : ((Nat.log 2 y : ℝ) + 1) ^ (2 * (A_main : ℝ)) ≤ C_scale * (Real.log (t : ℝ) + 1) ^ M := by
      rw [show 2 * (A_main : ℝ) = ((2 * A_main : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc ((Nat.log 2 y : ℝ) + 1) ^ (2 * A_main)
          ≤ ((Nat.log 2 y : ℝ) + 1) ^ M := pow_le_pow_right₀ hlog2_ge1 (by omega)
        _ ≤ ((8 * ((r + 1 : ℕ) : ℝ)) * (Real.log (t : ℝ) + 1)) ^ M :=
            pow_le_pow_left₀ (by positivity) hlog2_y M
        _ = C_scale * (Real.log (t : ℝ) + 1) ^ M := mul_pow _ _ M
    have hHk_eq : (H : ℝ) ^ k = (t : ℝ) ^ (4 * k) := by
      dsimp only [H]; push_cast; rw [← pow_mul]
    rw [hA_eq] at hprodA
    calc |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A|
        ≤ (2 : ℝ) ^ (r * r + r) * (H : ℝ) ^ k * ∏ p ∈ P0, (1 + (3 : ℝ) ^ r / (p : ℝ)) := hm
      _ ≤ (2 : ℝ) ^ (r * r + r) * (t : ℝ) ^ (4 * k) *
            (Real.exp (5 * (A_main : ℝ) / 2) * (C_scale * (Real.log (t : ℝ) + 1) ^ M)) := by
          rw [hHk_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hA_eq] at hprodA ⊢
          exact hprodA.trans (mul_le_mul_of_nonneg_left hpowA (by positivity))
      _ = C_main * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M := by dsimp only [C_main]; ring
  -- Combine tail + main <= (C_tail + C_main) * t^(4k) * (log t + 1)^M <= t^(4k) * t <= t^(5k)!
  have h1_le_t4k : (1 : ℝ) ≤ (t : ℝ) ^ (4 * k) :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ t))
  have hlog_nn : 0 ≤ (Real.log (t : ℝ) + 1) ^ M :=
    pow_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t) : (1 : ℝ) ≤ (t : ℝ))]) M
  have htail_le : C_tail * (Real.log (t : ℝ) + 1) ^ M ≤
      C_tail * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M := by
    have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail, C_scale]; positivity
    have := mul_le_mul_of_nonneg_left h1_le_t4k hCtail_nn
    have := mul_le_mul_of_nonneg_right this hlog_nn
    linarith
  have ht_le_tk : (t : ℝ) ≤ (t : ℝ) ^ k := by
    calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (t : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) (by omega)
  have htri : (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A ≤
      |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A -
       (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A| +
      |(r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A| := by
    have := le_abs_self ((r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A -
      (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A)
    have := le_abs_self ((r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centeredP A)
    linarith
  have hfinal : (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A ≤
      (t : ℝ) ^ (5 * k) := by
    calc (r.factorial : ℝ) * ∑ A ∈ (Finset.range H).powersetCard r, centered A
        ≤ C_tail * (Real.log (t : ℝ) + 1) ^ M +
          C_main * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M := htri.trans (add_le_add htail_total hmain_total)
      _ ≤ C_tail * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M +
          C_main * (t : ℝ) ^ (4 * k) * (Real.log (t : ℝ) + 1) ^ M := add_le_add_left htail_le _
      _ = (t : ℝ) ^ (4 * k) * (C_tot * (Real.log (t : ℝ) + 1) ^ M) := by dsimp only [C_tot]; ring
      _ ≤ (t : ℝ) ^ (4 * k) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_log (by positivity)
      _ ≤ (t : ℝ) ^ (4 * k) * (t : ℝ) ^ k := mul_le_mul_of_nonneg_left ht_le_tk (by positivity)
      _ = (t : ℝ) ^ (5 * k) := by rw [← pow_add, show 4 * k + k = 5 * k by omega]
  exact hfinal


end OMA.P_Erdos30_erdos_30_R1_H1_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H1_R3_H3_R1.H1 :=
  OMA.P_Erdos30_erdos_30_R1_H1_R3_H3_R1_H1.solve_H1
