import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1`
-/

namespace OMA.OddWeirdW18_W18_AS10


private def sumDivLoop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let k := d + 1
    let add := if Nat.beq (n % k) 0 then (if Nat.beq (k * k) n then k else k + n / k) else 0
    add + sumDivLoop n d

private lemma sumDivLoop_eq_sum (n : ℕ) : ∀ m,
    sumDivLoop n m = ∑ d ∈ (Finset.Icc 1 m).filter (· ∣ n), (if d * d = n then d else d + n / d)
  | 0 => by simp [sumDivLoop]
  | m + 1 => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.filter_insert, sumDivLoop, sumDivLoop_eq_sum n m]
    by_cases hd : m + 1 ∣ n
    · have hbq : Nat.beq (n % (m + 1)) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      simp only [hd, hbq, ↓reduceIte, Finset.sum_insert (by simp [hnm] : m + 1 ∉ (Finset.Icc 1 m).filter (· ∣ n))]
      by_cases hsq : (m + 1) * (m + 1) = n
      · simp [hsq]
      · have hnsq : Nat.beq ((m + 1) * (m + 1)) n = false := by
          rw [Bool.eq_false_iff]; intro h; exact hsq (Nat.beq_eq.mp h)
        simp [hsq, hnsq]
    · have hbq : Nat.beq (n % (m + 1)) 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h))
      simp [hd, hbq]

private lemma sumDivLoop_sqrt_eq {n : ℕ} (hn : 0 < n) :
    sumDivLoop n (Nat.sqrt n) = ∑ d ∈ n.divisors, d := by
  set m := Nat.sqrt n
  have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  have hle : m * m ≤ n := Nat.sqrt_le n
  set Slo := (Finset.Icc 1 m).filter (· ∣ n)
  set Slt := Slo.filter (fun d => d * d ≠ n)
  set Shi := Slt.image (fun d => n / d)
  have hdisj : Disjoint Slo Shi := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Slo, Finset.mem_filter, Finset.mem_Icc] at hx1
    simp only [Shi, Slt, Slo, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx2
    obtain ⟨d, ⟨⟨⟨hd1, hdm⟩, hdn⟩, hnsq⟩, hdx⟩ := hx2
    have hmul : d * x = n := by rw [← hdx]; exact Nat.mul_div_cancel' hdn
    have hle1 : d * x ≤ m * m := Nat.mul_le_mul hdm hx1.1.2
    have hsq : d * d = n := by
      have : d = m := by nlinarith
      have : x = m := by nlinarith
      nlinarith
    exact hnsq hsq
  have hunion : n.divisors = Slo ∪ Shi := by
    ext x
    simp only [Nat.mem_divisors, Finset.mem_union, Slo, Shi, Slt, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hxd, _⟩
      have hxpos : 1 ≤ x := Nat.pos_of_dvd_of_pos hxd hn
      by_cases hxm : x ≤ m
      · exact Or.inl ⟨⟨hxpos, hxm⟩, hxd⟩
      · right
        refine ⟨n / x, ⟨⟨⟨?_, ?_⟩, Nat.div_dvd_of_dvd hxd⟩, ?_⟩, Nat.div_div_self hxd (by omega)⟩
        · exact Nat.div_pos (Nat.le_of_dvd hn hxd) hxpos
        · by_contra hgt
          have h1 : (m + 1) * (m + 1) ≤ (n / x) * x := Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.div_mul_cancel hxd] at h1; linarith only [h1, hlt]
        · intro hsq
          have hmul : (n / x) * x = n := Nat.div_mul_cancel hxd
          have hxx : (m + 1) * (m + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
          nlinarith
    · rintro (⟨⟨_, _⟩, hxd⟩ | ⟨d, ⟨⟨⟨_, _⟩, hdn⟩, _⟩, rfl⟩)
      · exact ⟨hxd, by omega⟩
      · exact ⟨Nat.div_dvd_of_dvd hdn, by omega⟩
  have hinj : Set.InjOn (fun d => n / d) (Slt : Set ℕ) := by
    intro a ha b hb hab
    simp only [Slt, Slo, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    have ha_eq : a * (n / a) = n := Nat.mul_div_cancel' ha.1.2
    have hb_eq : b * (n / b) = n := Nat.mul_div_cancel' hb.1.2
    have hq_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha.1.2) ha.1.1.1
    dsimp only at hab
    rw [hab] at ha_eq
    have : a * (n / b) = b * (n / b) := ha_eq.trans hb_eq.symm
    exact Nat.eq_of_mul_eq_mul_right (by rwa [← hab]) this
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, sumDivLoop_eq_sum n m]
  have hpart : ∑ d ∈ Slo, (if d * d = n then d else d + n / d) =
      (∑ d ∈ Slo, d) + ∑ d ∈ Slo, (if d * d = n then 0 else n / d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> omega
  rw [hpart]
  congr 1
  symm
  rw [show Slt = Slo.filter (fun d => d * d ≠ n) from rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d * d = n <;> simp [h]

private lemma pseudoperfect_of_list {n : ℕ} (hn : 0 < n) (L : List ℕ)
    (hnd : L.Nodup) (hdiv : L.all (fun d => Nat.beq (n % d) 0 && Nat.blt d n) = true)
    (hsum : L.sum = n) : n.Pseudoperfect := by
  refine ⟨hn, L.toFinset, ?_, ?_⟩
  · intro d hd
    have hmem := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hdiv d hmem
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum

private lemma dvd_three_of_le_82400 {n : ℕ} (hle : n ≤ 82400) (hodd : Odd n)
    (hcases : (3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
              (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
              (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) : 3 ∣ n := by
  rcases hcases with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨hn3, h5, hcard⟩
  · exact h3
  · exact h3
  · exfalso
    have hn_pos : 0 < n := by obtain ⟨k, rfl⟩ := hodd; omega
    have h5m : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, by omega⟩
    have her : 6 ≤ (n.primeFactors.erase 5).card := by
      have := Finset.card_erase_of_mem h5m; omega
    have hall7 : ∀ p ∈ n.primeFactors.erase 5, 7 ≤ p := by
      intro p hp
      have hpne : p ≠ 5 := (Finset.mem_erase.mp hp).1
      have hpm := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
      have hp_prime := hpm.1
      have hp_dvd := hpm.2.1
      have hp2 : p ≠ 2 := by
        intro h2; subst h2; obtain ⟨k, hk⟩ := hodd; obtain ⟨m, hm⟩ := hp_dvd; omega
      have hp3 : p ≠ 3 := by intro h3; subst h3; exact hn3 hp_dvd
      have hp4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by norm_num)
      have hp6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by norm_num)
      have := hp_prime.two_le
      omega
    have hprod_er : 7 ^ 6 ≤ ∏ p ∈ n.primeFactors.erase 5, p := by
      calc 7 ^ 6 ≤ 7 ^ (n.primeFactors.erase 5).card := Nat.pow_le_pow_right (by decide) her
        _ = ∏ _p ∈ n.primeFactors.erase 5, 7 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ n.primeFactors.erase 5, p := Finset.prod_le_prod' fun p hp => hall7 p hp
    have hprod_all : 5 * 7 ^ 6 ≤ ∏ p ∈ n.primeFactors, p := by
      rw [← Finset.mul_prod_erase n.primeFactors (fun p => p) h5m]
      exact Nat.mul_le_mul_left 5 hprod_er
    have hdvd_n : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hle_n : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn_pos hdvd_n
    have hbig : 82400 < 5 * 7 ^ 6 := by norm_num
    omega


private def POA_SMALL : List ℕ := [945, 1575, 2205, 3465, 4095, 5355, 5775, 5985, 6435, 6825, 7245, 7425, 8085, 8415, 8925, 9135, 9555, 9765, 11655, 12705, 12915, 13545, 14805, 15015, 16695, 18585, 19215, 19635, 21105, 21945, 22365, 22995, 23205, 24885, 25935, 26145, 26565, 28035, 28215, 29835, 30555, 31395, 31815, 32445, 33345, 33495, 33915, 34155, 35805, 39585, 41055]
private def POA_BAND : List ℕ := [42315, 42735, 43065, 45885, 46035, 47025, 47355, 49665, 49725, 49875, 50505, 51765, 54285, 55575, 55965, 56925, 58695, 61215, 64155, 67275, 68145, 69825, 70455, 71775, 72345, 76725, 77385, 78975, 80535, 81081, 82005]

private lemma poa_small_abundant : POA_SMALL.all (fun a => Nat.blt 0 a && Nat.blt a 41201 && Nat.blt (2 * a) (sumDivLoop a (Nat.sqrt a))) = true := by decide +kernel

private def checkOne (n : ℕ) : Bool :=
  POA_BAND.elem n || POA_SMALL.any (fun a => Nat.beq (n % a) 0) || Nat.ble (sumDivLoop n (Nat.sqrt n)) (2 * n)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | k, cnt + 1 => checkOne (6 * k + 3) && checkRange (k + 1) cnt

private lemma checkRange_sound : ∀ k cnt, checkRange k cnt = true → ∀ j, k ≤ j → j < k + cnt → checkOne (6 * j + 3) = true
  | _, 0, _, _, h1, h2 => by omega
  | k, cnt + 1, hc, j, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at hc
    by_cases heq : j = k
    · rw [heq]; exact hc.1
    · exact checkRange_sound (k + 1) cnt hc.2 j (by omega) (by omega)

private lemma ok_band_0 : checkRange 6867 160 = true := by decide +kernel
private lemma ok_band_1 : checkRange 7027 160 = true := by decide +kernel
private lemma ok_band_2 : checkRange 7187 160 = true := by decide +kernel
private lemma ok_band_3 : checkRange 7347 160 = true := by decide +kernel
private lemma ok_band_4 : checkRange 7507 160 = true := by decide +kernel
private lemma ok_band_5 : checkRange 7667 160 = true := by decide +kernel
private lemma ok_band_6 : checkRange 7827 160 = true := by decide +kernel
private lemma ok_band_7 : checkRange 7987 160 = true := by decide +kernel
private lemma ok_band_8 : checkRange 8147 160 = true := by decide +kernel
private lemma ok_band_9 : checkRange 8307 160 = true := by decide +kernel
private lemma ok_band_10 : checkRange 8467 160 = true := by decide +kernel
private lemma ok_band_11 : checkRange 8627 160 = true := by decide +kernel
private lemma ok_band_12 : checkRange 8787 160 = true := by decide +kernel
private lemma ok_band_13 : checkRange 8947 160 = true := by decide +kernel
private lemma ok_band_14 : checkRange 9107 160 = true := by decide +kernel
private lemma ok_band_15 : checkRange 9267 160 = true := by decide +kernel
private lemma ok_band_16 : checkRange 9427 160 = true := by decide +kernel
private lemma ok_band_17 : checkRange 9587 160 = true := by decide +kernel
private lemma ok_band_18 : checkRange 9747 160 = true := by decide +kernel
private lemma ok_band_19 : checkRange 9907 160 = true := by decide +kernel
private lemma ok_band_20 : checkRange 10067 160 = true := by decide +kernel
private lemma ok_band_21 : checkRange 10227 160 = true := by decide +kernel
private lemma ok_band_22 : checkRange 10387 160 = true := by decide +kernel
private lemma ok_band_23 : checkRange 10547 160 = true := by decide +kernel
private lemma ok_band_24 : checkRange 10707 160 = true := by decide +kernel
private lemma ok_band_25 : checkRange 10867 160 = true := by decide +kernel
private lemma ok_band_26 : checkRange 11027 160 = true := by decide +kernel
private lemma ok_band_27 : checkRange 11187 160 = true := by decide +kernel
private lemma ok_band_28 : checkRange 11347 160 = true := by decide +kernel
private lemma ok_band_29 : checkRange 11507 160 = true := by decide +kernel
private lemma ok_band_30 : checkRange 11667 160 = true := by decide +kernel
private lemma ok_band_31 : checkRange 11827 160 = true := by decide +kernel
private lemma ok_band_32 : checkRange 11987 160 = true := by decide +kernel
private lemma ok_band_33 : checkRange 12147 160 = true := by decide +kernel
private lemma ok_band_34 : checkRange 12307 160 = true := by decide +kernel
private lemma ok_band_35 : checkRange 12467 160 = true := by decide +kernel
private lemma ok_band_36 : checkRange 12627 160 = true := by decide +kernel
private lemma ok_band_37 : checkRange 12787 160 = true := by decide +kernel
private lemma ok_band_38 : checkRange 12947 160 = true := by decide +kernel
private lemma ok_band_39 : checkRange 13107 160 = true := by decide +kernel
private lemma ok_band_40 : checkRange 13267 160 = true := by decide +kernel
private lemma ok_band_41 : checkRange 13427 160 = true := by decide +kernel
private lemma ok_band_42 : checkRange 13587 146 = true := by decide +kernel

private lemma checkOne_all (k : ℕ) (hk1 : 6867 ≤ k) (hk2 : k ≤ 13732) : checkOne (6 * k + 3) = true := by
  by_cases hc0 : k ≤ 7026
  · exact checkRange_sound 6867 160 ok_band_0 k (by omega) (by omega)
  by_cases hc1 : k ≤ 7186
  · exact checkRange_sound 7027 160 ok_band_1 k (by omega) (by omega)
  by_cases hc2 : k ≤ 7346
  · exact checkRange_sound 7187 160 ok_band_2 k (by omega) (by omega)
  by_cases hc3 : k ≤ 7506
  · exact checkRange_sound 7347 160 ok_band_3 k (by omega) (by omega)
  by_cases hc4 : k ≤ 7666
  · exact checkRange_sound 7507 160 ok_band_4 k (by omega) (by omega)
  by_cases hc5 : k ≤ 7826
  · exact checkRange_sound 7667 160 ok_band_5 k (by omega) (by omega)
  by_cases hc6 : k ≤ 7986
  · exact checkRange_sound 7827 160 ok_band_6 k (by omega) (by omega)
  by_cases hc7 : k ≤ 8146
  · exact checkRange_sound 7987 160 ok_band_7 k (by omega) (by omega)
  by_cases hc8 : k ≤ 8306
  · exact checkRange_sound 8147 160 ok_band_8 k (by omega) (by omega)
  by_cases hc9 : k ≤ 8466
  · exact checkRange_sound 8307 160 ok_band_9 k (by omega) (by omega)
  by_cases hc10 : k ≤ 8626
  · exact checkRange_sound 8467 160 ok_band_10 k (by omega) (by omega)
  by_cases hc11 : k ≤ 8786
  · exact checkRange_sound 8627 160 ok_band_11 k (by omega) (by omega)
  by_cases hc12 : k ≤ 8946
  · exact checkRange_sound 8787 160 ok_band_12 k (by omega) (by omega)
  by_cases hc13 : k ≤ 9106
  · exact checkRange_sound 8947 160 ok_band_13 k (by omega) (by omega)
  by_cases hc14 : k ≤ 9266
  · exact checkRange_sound 9107 160 ok_band_14 k (by omega) (by omega)
  by_cases hc15 : k ≤ 9426
  · exact checkRange_sound 9267 160 ok_band_15 k (by omega) (by omega)
  by_cases hc16 : k ≤ 9586
  · exact checkRange_sound 9427 160 ok_band_16 k (by omega) (by omega)
  by_cases hc17 : k ≤ 9746
  · exact checkRange_sound 9587 160 ok_band_17 k (by omega) (by omega)
  by_cases hc18 : k ≤ 9906
  · exact checkRange_sound 9747 160 ok_band_18 k (by omega) (by omega)
  by_cases hc19 : k ≤ 10066
  · exact checkRange_sound 9907 160 ok_band_19 k (by omega) (by omega)
  by_cases hc20 : k ≤ 10226
  · exact checkRange_sound 10067 160 ok_band_20 k (by omega) (by omega)
  by_cases hc21 : k ≤ 10386
  · exact checkRange_sound 10227 160 ok_band_21 k (by omega) (by omega)
  by_cases hc22 : k ≤ 10546
  · exact checkRange_sound 10387 160 ok_band_22 k (by omega) (by omega)
  by_cases hc23 : k ≤ 10706
  · exact checkRange_sound 10547 160 ok_band_23 k (by omega) (by omega)
  by_cases hc24 : k ≤ 10866
  · exact checkRange_sound 10707 160 ok_band_24 k (by omega) (by omega)
  by_cases hc25 : k ≤ 11026
  · exact checkRange_sound 10867 160 ok_band_25 k (by omega) (by omega)
  by_cases hc26 : k ≤ 11186
  · exact checkRange_sound 11027 160 ok_band_26 k (by omega) (by omega)
  by_cases hc27 : k ≤ 11346
  · exact checkRange_sound 11187 160 ok_band_27 k (by omega) (by omega)
  by_cases hc28 : k ≤ 11506
  · exact checkRange_sound 11347 160 ok_band_28 k (by omega) (by omega)
  by_cases hc29 : k ≤ 11666
  · exact checkRange_sound 11507 160 ok_band_29 k (by omega) (by omega)
  by_cases hc30 : k ≤ 11826
  · exact checkRange_sound 11667 160 ok_band_30 k (by omega) (by omega)
  by_cases hc31 : k ≤ 11986
  · exact checkRange_sound 11827 160 ok_band_31 k (by omega) (by omega)
  by_cases hc32 : k ≤ 12146
  · exact checkRange_sound 11987 160 ok_band_32 k (by omega) (by omega)
  by_cases hc33 : k ≤ 12306
  · exact checkRange_sound 12147 160 ok_band_33 k (by omega) (by omega)
  by_cases hc34 : k ≤ 12466
  · exact checkRange_sound 12307 160 ok_band_34 k (by omega) (by omega)
  by_cases hc35 : k ≤ 12626
  · exact checkRange_sound 12467 160 ok_band_35 k (by omega) (by omega)
  by_cases hc36 : k ≤ 12786
  · exact checkRange_sound 12627 160 ok_band_36 k (by omega) (by omega)
  by_cases hc37 : k ≤ 12946
  · exact checkRange_sound 12787 160 ok_band_37 k (by omega) (by omega)
  by_cases hc38 : k ≤ 13106
  · exact checkRange_sound 12947 160 ok_band_38 k (by omega) (by omega)
  by_cases hc39 : k ≤ 13266
  · exact checkRange_sound 13107 160 ok_band_39 k (by omega) (by omega)
  by_cases hc40 : k ≤ 13426
  · exact checkRange_sound 13267 160 ok_band_40 k (by omega) (by omega)
  by_cases hc41 : k ≤ 13586
  · exact checkRange_sound 13427 160 ok_band_41 k (by omega) (by omega)
  by_cases hc42 : k ≤ 13732
  · exact checkRange_sound 13587 146 ok_band_42 k (by omega) (by omega)
  omega

private lemma pp_42315 : Nat.Pseudoperfect 42315 :=
  pseudoperfect_of_list (by decide) [3, 105, 273, 455, 465, 651, 1085, 1209, 1365, 2015, 2821, 3255, 6045, 8463, 14105] (by decide) (by decide) (by decide)
private lemma pp_42735 : Nat.Pseudoperfect 42735 :=
  pseudoperfect_of_list (by decide) [11, 55, 555, 777, 1155, 1221, 1295, 2035, 2849, 3885, 6105, 8547, 14245] (by decide) (by decide) (by decide)
private lemma pp_43065 : Nat.Pseudoperfect 43065 :=
  pseudoperfect_of_list (by decide) [5, 45, 99, 135, 145, 165, 261, 297, 319, 435, 495, 783, 957, 1305, 1485, 1595, 2871, 3915, 4785, 8613, 14355] (by decide) (by decide) (by decide)
private lemma pp_45885 : Nat.Pseudoperfect 45885 :=
  pseudoperfect_of_list (by decide) [1, 7, 57, 115, 133, 161, 285, 345, 399, 437, 483, 665, 805, 1311, 1995, 2185, 2415, 3059, 6555, 9177, 15295] (by decide) (by decide) (by decide)
private lemma pp_46035 : Nat.Pseudoperfect 46035 :=
  pseudoperfect_of_list (by decide) [1, 11, 33, 45, 55, 93, 99, 135, 155, 165, 279, 297, 341, 465, 495, 837, 1023, 1395, 1485, 1705, 3069, 4185, 5115, 9207, 15345] (by decide) (by decide) (by decide)
private lemma pp_47025 : Nat.Pseudoperfect 47025 :=
  pseudoperfect_of_list (by decide) [1, 5, 171, 627, 825, 855, 1045, 1425, 1881, 2475, 3135, 4275, 5225, 9405, 15675] (by decide) (by decide) (by decide)
private lemma pp_47355 : Nat.Pseudoperfect 47355 :=
  pseudoperfect_of_list (by decide) [33, 165, 615, 861, 1155, 1353, 1435, 2255, 3157, 4305, 6765, 9471, 15785] (by decide) (by decide) (by decide)
private lemma pp_49665 : Nat.Pseudoperfect 49665 :=
  pseudoperfect_of_list (by decide) [33, 231, 645, 903, 1155, 1419, 1505, 2365, 3311, 4515, 7095, 9933, 16555] (by decide) (by decide) (by decide)
private lemma pp_49725 : Nat.Pseudoperfect 49725 :=
  pseudoperfect_of_list (by decide) [3, 255, 585, 663, 765, 975, 1105, 1275, 1989, 2925, 3315, 3825, 5525, 9945, 16575] (by decide) (by decide) (by decide)
private lemma pp_49875 : Nat.Pseudoperfect 49875 :=
  pseudoperfect_of_list (by decide) [1, 5, 35, 57, 75, 95, 105, 125, 133, 175, 285, 375, 399, 475, 525, 665, 875, 1425, 1995, 2375, 2625, 3325, 7125, 9975, 16625] (by decide) (by decide) (by decide)
private lemma pp_50505 : Nat.Pseudoperfect 50505 :=
  pseudoperfect_of_list (by decide) [1, 13, 39, 273, 455, 481, 555, 777, 1295, 1365, 1443, 2405, 3367, 3885, 7215, 10101, 16835] (by decide) (by decide) (by decide)
private lemma pp_51765 : Nat.Pseudoperfect 51765 :=
  pseudoperfect_of_list (by decide) [5, 29, 85, 87, 105, 119, 145, 203, 255, 357, 435, 493, 595, 609, 1015, 1479, 1785, 2465, 3045, 3451, 7395, 10353, 17255] (by decide) (by decide) (by decide)
private lemma pp_54285 : Nat.Pseudoperfect 54285 :=
  pseudoperfect_of_list (by decide) [11, 385, 705, 987, 1155, 1551, 1645, 2585, 3619, 4935, 7755, 10857, 18095] (by decide) (by decide) (by decide)
private lemma pp_55575 : Nat.Pseudoperfect 55575 :=
  pseudoperfect_of_list (by decide) [1, 15, 325, 475, 585, 741, 855, 975, 1235, 1425, 2223, 2925, 3705, 4275, 6175, 11115, 18525] (by decide) (by decide) (by decide)
private lemma pp_55965 : Nat.Pseudoperfect 55965 :=
  pseudoperfect_of_list (by decide) [1, 65, 205, 287, 455, 533, 615, 861, 1365, 1435, 1599, 2665, 3731, 4305, 7995, 11193, 18655] (by decide) (by decide) (by decide)
private lemma pp_56925 : Nat.Pseudoperfect 56925 :=
  pseudoperfect_of_list (by decide) [1, 3, 55, 275, 575, 759, 825, 1035, 1265, 1725, 2277, 2475, 3795, 5175, 6325, 11385, 18975] (by decide) (by decide) (by decide)
private lemma pp_58695 : Nat.Pseudoperfect 58695 :=
  pseudoperfect_of_list (by decide) [1, 3, 5, 91, 273, 301, 455, 559, 645, 903, 1365, 1505, 1677, 2795, 3913, 4515, 8385, 11739, 19565] (by decide) (by decide) (by decide)
private lemma pp_61215 : Nat.Pseudoperfect 61215 :=
  pseudoperfect_of_list (by decide) [11, 583, 795, 1113, 1155, 1749, 1855, 2915, 4081, 5565, 8745, 12243, 20405] (by decide) (by decide) (by decide)
private lemma pp_64155 : Nat.Pseudoperfect 64155 :=
  pseudoperfect_of_list (by decide) [1, 3, 65, 235, 273, 329, 455, 611, 705, 987, 1365, 1645, 1833, 3055, 4277, 4935, 9165, 12831, 21385] (by decide) (by decide) (by decide)
private lemma pp_67275 : Nat.Pseudoperfect 67275 :=
  pseudoperfect_of_list (by decide) [1, 45, 117, 225, 299, 325, 345, 575, 585, 897, 975, 1035, 1495, 1725, 2691, 2925, 4485, 5175, 7475, 13455, 22425] (by decide) (by decide) (by decide)
private lemma pp_68145 : Nat.Pseudoperfect 68145 :=
  pseudoperfect_of_list (by decide) [3, 35, 105, 649, 885, 1155, 1239, 1947, 2065, 3245, 4543, 6195, 9735, 13629, 22715] (by decide) (by decide) (by decide)
private lemma pp_69825 : Nat.Pseudoperfect 69825 :=
  pseudoperfect_of_list (by decide) [1, 3, 7, 175, 475, 525, 665, 735, 931, 1225, 1425, 1995, 2793, 3325, 3675, 4655, 9975, 13965, 23275] (by decide) (by decide) (by decide)
private lemma pp_70455 : Nat.Pseudoperfect 70455 :=
  pseudoperfect_of_list (by decide) [1, 3, 183, 671, 915, 1155, 1281, 2013, 2135, 3355, 4697, 6405, 10065, 14091, 23485] (by decide) (by decide) (by decide)
private lemma pp_71775 : Nat.Pseudoperfect 71775 :=
  pseudoperfect_of_list (by decide) [33, 319, 435, 495, 725, 825, 957, 1305, 1595, 2175, 2475, 2871, 4785, 6525, 7975, 14355, 23925] (by decide) (by decide) (by decide)
private lemma pp_72345 : Nat.Pseudoperfect 72345 :=
  pseudoperfect_of_list (by decide) [1, 5, 39, 105, 195, 265, 273, 371, 455, 689, 795, 1113, 1365, 1855, 2067, 3445, 4823, 5565, 10335, 14469, 24115] (by decide) (by decide) (by decide)
private lemma pp_76725 : Nat.Pseudoperfect 76725 :=
  pseudoperfect_of_list (by decide) [3, 15, 279, 341, 465, 495, 775, 825, 1023, 1395, 1705, 2325, 2475, 3069, 5115, 6975, 8525, 15345, 25575] (by decide) (by decide) (by decide)
private lemma pp_77385 : Nat.Pseudoperfect 77385 :=
  pseudoperfect_of_list (by decide) [11, 77, 231, 737, 1005, 1155, 1407, 2211, 2345, 3685, 5159, 7035, 11055, 15477, 25795] (by decide) (by decide) (by decide)
private lemma pp_78975 : Nat.Pseudoperfect 78975 :=
  pseudoperfect_of_list (by decide) [5, 15, 25, 27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 243, 325, 351, 405, 585, 675, 975, 1053, 1215, 1755, 2025, 2925, 3159, 5265, 6075, 8775, 15795, 26325] (by decide) (by decide) (by decide)
private lemma pp_80535 : Nat.Pseudoperfect 80535 :=
  pseudoperfect_of_list (by decide) [1, 13, 39, 91, 105, 177, 195, 273, 295, 413, 455, 767, 885, 1239, 1365, 2065, 2301, 3835, 5369, 6195, 11505, 16107, 26845] (by decide) (by decide) (by decide)
private lemma pp_81081 : Nat.Pseudoperfect 81081 :=
  pseudoperfect_of_list (by decide) [1, 13, 99, 117, 143, 189, 231, 273, 297, 351, 429, 567, 693, 819, 891, 1001, 1053, 1287, 2079, 2457, 3003, 3861, 6237, 7371, 9009, 11583, 27027] (by decide) (by decide) (by decide)
private lemma pp_82005 : Nat.Pseudoperfect 82005 :=
  pseudoperfect_of_list (by decide) [1, 21, 385, 781, 1065, 1155, 1491, 2343, 2485, 3905, 5467, 7455, 11715, 16401, 27335] (by decide) (by decide) (by decide)

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _h21 hodd hab hprim hcases
  have h3 : 3 ∣ n := dvd_three_of_le_82400 (by omega) hodd hcases
  have hmod6 : n % 6 = 3 := by
    obtain ⟨m, hm⟩ := h3; obtain ⟨r, hr⟩ := hodd; omega
  set k := n / 6
  have hn_k : n = 6 * k + 3 := by omega
  have hchk : checkOne n = true := by
    rw [hn_k]; exact checkOne_all k (by omega) (by omega)
  simp only [checkOne, Bool.or_eq_true] at hchk
  rcases hchk with (hmem | hdvd_sm) | hdef
  · have hn_in : n ∈ POA_BAND := List.mem_of_elem_eq_true hmem
    simp only [POA_BAND, List.mem_cons, List.not_mem_nil, or_false] at hn_in
    rcases hn_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pp_42315
    · exact pp_42735
    · exact pp_43065
    · exact pp_45885
    · exact pp_46035
    · exact pp_47025
    · exact pp_47355
    · exact pp_49665
    · exact pp_49725
    · exact pp_49875
    · exact pp_50505
    · exact pp_51765
    · exact pp_54285
    · exact pp_55575
    · exact pp_55965
    · exact pp_56925
    · exact pp_58695
    · exact pp_61215
    · exact pp_64155
    · exact pp_67275
    · exact pp_68145
    · exact pp_69825
    · exact pp_70455
    · exact pp_71775
    · exact pp_72345
    · exact pp_76725
    · exact pp_77385
    · exact pp_78975
    · exact pp_80535
    · exact pp_81081
    · exact pp_82005
  · exfalso
    simp only [List.any_eq_true, Nat.beq_eq] at hdvd_sm
    obtain ⟨a, ha_mem, ha_mod⟩ := hdvd_sm
    have ha_props := List.all_eq_true.mp poa_small_abundant a ha_mem
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha_props
    have ha_dvd : a ∣ n := Nat.dvd_of_mod_eq_zero ha_mod
    have ha_prop : a ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨ha_dvd, by omega⟩
    have ha_def := hprim a ha_prop
    unfold Nat.Deficient at ha_def
    have hsum_a := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := a)
    have hloop_a := sumDivLoop_sqrt_eq ha_props.1.1
    omega
  · exfalso
    have hle_sum : sumDivLoop n (Nat.sqrt n) ≤ 2 * n := Nat.ble_eq.mp hdef
    rw [sumDivLoop_sqrt_eq (by omega)] at hle_sum
    have hab2 := Nat.abundant_iff_sum_divisors.mp hab
    omega

end OMA.OddWeirdW18_W18_AS10

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.OddWeirdW18_W18_AS10.main
