import OMAReductions.R_oeis_a351538_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Detecting a prime of the divisor sum whose predecessor does not divide the index. -/

open OMA.S_oeis_a351538 OMA.R_oeis_a351538_R1
open scoped ArithmeticFunction.sigma

private lemma witness (k r s : ℕ) (hr : r.Prime) (hs : s.Prime) (hsr : s < r)
    (hd : r ∣ sigma k) (hz : sigma k ≠ 0) (hn : ¬ r ∣ k)
    (hg : ∀ q : ℕ, s ≤ q → q < r → ¬ q ∣ k) : A351555 k ≠ 0 := by
  have ha : ¬ r ∣ A003961 k := by
    intro h
    obtain ⟨q, hq, he⟩ := dvd_A003961 hr h
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have hl : q < r := he ▸ next_prime_gt q hp
    have hqs : q < s := lt_of_not_ge fun hge => hg q hge hl hdiv
    have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hc : Nat.count Nat.Prime q < Nat.count Nat.Prime s := by
      apply hm.lt_iff_lt.mp
      rwa [Nat.nth_count hp, Nat.nth_count hs]
    have hle := hm.monotone (show Nat.count Nat.Prime q + 1 ≤ Nat.count Nat.Prime s from hc)
    rw [Nat.nth_count hs, ← he] at hle
    exact hsr.not_ge hle
  unfold A351555
  apply Nat.ne_of_gt
  refine Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hd, hz⟩,
    by have := hs.two_le; omega, ha, ?_⟩⟩
  rw [Nat.factorization_eq_zero_of_not_dvd hn]
  exact (hr.factorization_pos_of_dvd hz hd).ne

private lemma sigMul {m n a b : ℕ} (hc : m.Coprime n) (hm : sigma m = a)
    (hn : sigma n = b) : sigma (m * n) = a * b :=
  (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc).trans (congrArg₂ (· * ·) hm hn)

private lemma primePow {p e a : ℕ} (hp : p.Prime)
    (h : ∑ i ∈ Finset.range (e+1), p^i = a) : sigma (p ^ e) = a :=
  (ArithmeticFunction.sigma_one_apply_prime_pow hp).trans h

private lemma evalSum {k a m b : ℕ} (h : sigma m = b) (hk : k = m) (ha : a = b) :
    sigma k = a := by
  rw [hk, ha, h]

set_option maxHeartbeats 3000000 in
private lemma candidates (k : ℕ) (hl : 600 < k) (hu : k ≤ 1200) (hr : k % 4 = 2)
    (hs : ¬ Squarefree (k/2)) :
    k = 630 ∨ k = 650 ∨ k = 666 ∨ k = 686 ∨ k = 702 ∨ k = 722 ∨ k = 726 ∨ k = 738 ∨ k = 750 ∨ k = 774 ∨ k = 810 ∨ k = 846 ∨ k = 850 ∨ k = 882 ∨ k = 918 ∨ k = 950 ∨ k = 954 ∨ k = 990 ∨ k = 1014 ∨ k = 1026 ∨ k = 1050 ∨ k = 1058 ∨ k = 1062 ∨ k = 1078 ∨ k = 1098 ∨ k = 1134 ∨ k = 1150 ∨ k = 1170 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hd⟩ := hs
  have hu' : p * p ≤ 600 := (Nat.le_of_dvd (by omega : 0 < k / 2) hd).trans (by omega)
  have hp' : p ≤ 24 := by nlinarith
  have hp2 := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> first | decide | exact absurd hp (by norm_num)
  obtain ⟨t, ht⟩ := hd
  have htodd : t % 2 = 1 := by
    by_contra h
    have h0 : 2 ∣ t := by omega
    have hd : 2 ∣ k/2 := by rw [ht]; exact dvd_mul_of_dvd_right h0 _
    omega
  obtain ⟨u, rfl⟩ : ∃ u, t = 2*u+1 := ⟨t/2, by omega⟩
  have hk : k = 2 * (p * p * (2*u+1)) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hl' : 17 ≤ u := by omega
    have hu'' : u ≤ 32 := by omega
    rw [hk]
    interval_cases u <;> decide
  · have hl' : 6 ≤ u := by omega
    have hu'' : u ≤ 11 := by omega
    rw [hk]
    interval_cases u <;> decide
  · have hl' : 3 ≤ u := by omega
    have hu'' : u ≤ 5 := by omega
    rw [hk]
    interval_cases u <;> decide
  · have hl' : 1 ≤ u := by omega
    have hu'' : u ≤ 1 := by omega
    rw [hk]
    interval_cases u
    decide
  · have hl' : 1 ≤ u := by omega
    have hu'' : u ≤ 1 := by omega
    rw [hk]
    interval_cases u
    decide
  · omega
  · have hl' : 0 ≤ u := by omega
    have hu'' : u ≤ 0 := by omega
    rw [hk]
    interval_cases u
    decide
  · have hl' : 0 ≤ u := by omega
    have hu'' : u ≤ 0 := by omega
    rw [hk]
    interval_cases u
    decide
private lemma sigma2pow1 : sigma (2^1) = 3 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma3pow2 : sigma (3^2) = 13 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma5pow1 : sigma (5^1) = 6 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma7pow1 : sigma (7^1) = 8 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma5pow2 : sigma (5^2) = 31 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma13pow1 : sigma (13^1) = 14 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma37pow1 : sigma (37^1) = 38 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma7pow3 : sigma (7^3) = 400 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma3pow3 : sigma (3^3) = 40 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma19pow2 : sigma (19^2) = 381 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma3pow1 : sigma (3^1) = 4 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma11pow2 : sigma (11^2) = 133 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma41pow1 : sigma (41^1) = 42 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma5pow3 : sigma (5^3) = 156 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma43pow1 : sigma (43^1) = 44 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma3pow4 : sigma (3^4) = 121 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma47pow1 : sigma (47^1) = 48 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma17pow1 : sigma (17^1) = 18 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma7pow2 : sigma (7^2) = 57 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma19pow1 : sigma (19^1) = 20 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma53pow1 : sigma (53^1) = 54 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma11pow1 : sigma (11^1) = 12 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma13pow2 : sigma (13^2) = 183 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma23pow2 : sigma (23^2) = 553 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma59pow1 : sigma (59^1) = 60 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma61pow1 : sigma (61^1) = 62 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

private lemma sigma23pow1 : sigma (23^1) = 24 :=
  primePow (by norm_num) (by norm_num [Finset.sum_range_succ])

set_option maxRecDepth 2000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a351538_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro k hl hu ⟨hr,h4,h3⟩ _ _ hs
  have h9 : ¬ 9 ∣ sigma k := by
    intro hd
    have hv := (Nat.prime_three.pow_dvd_iff_le_factorization
      (by omega : sigma k ≠ 0)).mp (show 3^2 ∣ sigma k from hd)
    omega
  rcases candidates k hl hu hr hs with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : sigma 630 = 1872 :=
      evalSum (sigMul (by decide) (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma5pow1) sigma7pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 650 = 1302 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma5pow2) sigma13pow1) rfl rfl
    apply witness 650 31 29 (by norm_num) (by norm_num) (by decide)
    · rw [hv]; decide
    · rw [hv]; decide
    · decide
    · intro q l h; interval_cases q <;> decide
  · have hv : sigma 666 = 1482 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma37pow1) rfl rfl
    apply witness 666 13 11 (by norm_num) (by norm_num) (by decide)
    · rw [hv]; decide
    · rw [hv]; decide
    · decide
    · intro q l h; interval_cases q <;> decide
  · have hv : sigma 686 = 1200 :=
      evalSum (sigMul (by decide) sigma2pow1 sigma7pow3) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 702 = 1680 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow3) sigma13pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 722 = 1143 :=
      evalSum (sigMul (by decide) sigma2pow1 sigma19pow2) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 726 = 1596 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow1) sigma11pow2) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 738 = 1638 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma41pow1) rfl rfl
    rw [hv] at h9
    exact absurd (by decide) h9
  · have hv : sigma 750 = 1872 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow1) sigma5pow3) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 774 = 1716 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma43pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 810 = 2178 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow4) sigma5pow1) rfl rfl
    rw [hv] at h9
    exact absurd (by decide) h9
  · have hv : sigma 846 = 1872 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma47pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 850 = 1674 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma5pow2) sigma17pow1) rfl rfl
    rw [hv] at h9
    exact absurd (by decide) h9
  · have hv : sigma 882 = 2223 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma7pow2) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 918 = 2160 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow3) sigma17pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 950 = 1860 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma5pow2) sigma19pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 954 = 2106 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma53pow1) rfl rfl
    rw [hv] at h9
    exact absurd (by decide) h9
  · have hv : sigma 990 = 2808 :=
      evalSum (sigMul (by decide) (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma5pow1) sigma11pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1014 = 2196 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow1) sigma13pow2) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1026 = 2400 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow3) sigma19pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1050 = 2976 :=
      evalSum (sigMul (by decide) (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow1) sigma5pow2) sigma7pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1058 = 1659 :=
      evalSum (sigMul (by decide) sigma2pow1 sigma23pow2) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1062 = 2340 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma59pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1078 = 2052 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma7pow2) sigma11pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1098 = 2418 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma61pow1) rfl rfl
    apply witness 1098 13 11 (by norm_num) (by norm_num) (by decide)
    · rw [hv]; decide
    · rw [hv]; decide
    · decide
    · intro q l h; interval_cases q <;> decide
  · have hv : sigma 1134 = 2904 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow4) sigma7pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1150 = 2232 :=
      evalSum (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma5pow2) sigma23pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
  · have hv : sigma 1170 = 3276 :=
      evalSum (sigMul (by decide) (sigMul (by decide) (sigMul (by decide) sigma2pow1 sigma3pow2) sigma5pow1) sigma13pow1) rfl rfl
    rw [hv] at h4
    exact absurd h4 (by decide)
