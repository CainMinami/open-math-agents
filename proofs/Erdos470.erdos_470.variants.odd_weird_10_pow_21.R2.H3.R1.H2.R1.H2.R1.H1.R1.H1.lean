import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1`
-/

namespace OMA.OddWeirdW18_W18_AS8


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


private def POA_SMALL : List ℕ := [945, 1575, 2205, 3465, 4095, 5355, 5775, 5985, 6435, 6825, 7245, 7425, 8085, 8415, 8925, 9135, 9555, 9765, 11655, 12705, 12915, 13545, 14805, 15015, 16695, 18585, 19215, 19635]
private def POA_BAND : List ℕ := [21105, 21945, 22365, 22995, 23205, 24885, 25935, 26145, 26565, 28035, 28215, 29835, 30555]

private lemma poa_small_abundant : POA_SMALL.all (fun a => Nat.blt 0 a && Nat.blt a 20601 && Nat.blt (2 * a) (sumDivLoop a (Nat.sqrt a))) = true := by decide +kernel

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

private lemma ok_band_0 : checkRange 3433 160 = true := by decide +kernel
private lemma ok_band_1 : checkRange 3593 160 = true := by decide +kernel
private lemma ok_band_2 : checkRange 3753 160 = true := by decide +kernel
private lemma ok_band_3 : checkRange 3913 160 = true := by decide +kernel
private lemma ok_band_4 : checkRange 4073 160 = true := by decide +kernel
private lemma ok_band_5 : checkRange 4233 160 = true := by decide +kernel
private lemma ok_band_6 : checkRange 4393 160 = true := by decide +kernel
private lemma ok_band_7 : checkRange 4553 160 = true := by decide +kernel
private lemma ok_band_8 : checkRange 4713 160 = true := by decide +kernel
private lemma ok_band_9 : checkRange 4873 160 = true := by decide +kernel
private lemma ok_band_10 : checkRange 5033 117 = true := by decide +kernel

private lemma checkOne_all (k : ℕ) (hk1 : 3433 ≤ k) (hk2 : k ≤ 5149) : checkOne (6 * k + 3) = true := by
  by_cases hc0 : k ≤ 3592
  · exact checkRange_sound 3433 160 ok_band_0 k (by omega) (by omega)
  by_cases hc1 : k ≤ 3752
  · exact checkRange_sound 3593 160 ok_band_1 k (by omega) (by omega)
  by_cases hc2 : k ≤ 3912
  · exact checkRange_sound 3753 160 ok_band_2 k (by omega) (by omega)
  by_cases hc3 : k ≤ 4072
  · exact checkRange_sound 3913 160 ok_band_3 k (by omega) (by omega)
  by_cases hc4 : k ≤ 4232
  · exact checkRange_sound 4073 160 ok_band_4 k (by omega) (by omega)
  by_cases hc5 : k ≤ 4392
  · exact checkRange_sound 4233 160 ok_band_5 k (by omega) (by omega)
  by_cases hc6 : k ≤ 4552
  · exact checkRange_sound 4393 160 ok_band_6 k (by omega) (by omega)
  by_cases hc7 : k ≤ 4712
  · exact checkRange_sound 4553 160 ok_band_7 k (by omega) (by omega)
  by_cases hc8 : k ≤ 4872
  · exact checkRange_sound 4713 160 ok_band_8 k (by omega) (by omega)
  by_cases hc9 : k ≤ 5032
  · exact checkRange_sound 4873 160 ok_band_9 k (by omega) (by omega)
  by_cases hc10 : k ≤ 5149
  · exact checkRange_sound 5033 117 ok_band_10 k (by omega) (by omega)
  omega

private lemma pp_21105 : Nat.Pseudoperfect 21105 :=
  pseudoperfect_of_list (by decide) [1, 3, 45, 105, 201, 315, 335, 469, 603, 1005, 1407, 2345, 3015, 4221, 7035] (by decide) (by decide) (by decide)
private lemma pp_21945 : Nat.Pseudoperfect 21945 :=
  pseudoperfect_of_list (by decide) [1, 3, 19, 133, 627, 665, 1045, 1155, 1463, 1995, 3135, 4389, 7315] (by decide) (by decide) (by decide)
private lemma pp_22365 : Nat.Pseudoperfect 22365 :=
  pseudoperfect_of_list (by decide) [1, 5, 71, 105, 213, 315, 355, 497, 639, 1065, 1491, 2485, 3195, 4473, 7455] (by decide) (by decide) (by decide)
private lemma pp_22995 : Nat.Pseudoperfect 22995 :=
  pseudoperfect_of_list (by decide) [3, 15, 73, 105, 219, 315, 365, 511, 657, 1095, 1533, 2555, 3285, 4599, 7665] (by decide) (by decide) (by decide)
private lemma pp_23205 : Nat.Pseudoperfect 23205 :=
  pseudoperfect_of_list (by decide) [1, 5, 91, 357, 595, 663, 1105, 1365, 1547, 1785, 3315, 4641, 7735] (by decide) (by decide) (by decide)
private lemma pp_24885 : Nat.Pseudoperfect 24885 :=
  pseudoperfect_of_list (by decide) [9, 45, 79, 105, 237, 315, 395, 553, 711, 1185, 1659, 2765, 3555, 4977, 8295] (by decide) (by decide) (by decide)
private lemma pp_25935 : Nat.Pseudoperfect 25935 :=
  pseudoperfect_of_list (by decide) [3, 15, 195, 455, 665, 741, 1235, 1365, 1729, 1995, 3705, 5187, 8645] (by decide) (by decide) (by decide)
private lemma pp_26145 : Nat.Pseudoperfect 26145 :=
  pseudoperfect_of_list (by decide) [15, 63, 83, 105, 249, 315, 415, 581, 747, 1245, 1743, 2905, 3735, 5229, 8715] (by decide) (by decide) (by decide)
private lemma pp_26565 : Nat.Pseudoperfect 26565 :=
  pseudoperfect_of_list (by decide) [1, 11, 35, 385, 759, 805, 1155, 1265, 1771, 2415, 3795, 5313, 8855] (by decide) (by decide) (by decide)
private lemma pp_28035 : Nat.Pseudoperfect 28035 :=
  pseudoperfect_of_list (by decide) [1, 5, 45, 63, 89, 105, 267, 315, 445, 623, 801, 1335, 1869, 3115, 4005, 5607, 9345] (by decide) (by decide) (by decide)
private lemma pp_28215 : Nat.Pseudoperfect 28215 :=
  pseudoperfect_of_list (by decide) [3, 57, 209, 297, 495, 513, 627, 855, 1045, 1485, 1881, 2565, 3135, 5643, 9405] (by decide) (by decide) (by decide)
private lemma pp_29835 : Nat.Pseudoperfect 29835 :=
  pseudoperfect_of_list (by decide) [3, 9, 153, 221, 255, 351, 459, 585, 663, 765, 1105, 1755, 1989, 2295, 3315, 5967, 9945] (by decide) (by decide) (by decide)
private lemma pp_30555 : Nat.Pseudoperfect 30555 :=
  pseudoperfect_of_list (by decide) [1, 3, 15, 35, 45, 63, 97, 105, 291, 315, 485, 679, 873, 1455, 2037, 3395, 4365, 6111, 10185] (by decide) (by decide) (by decide)

theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    rcases hn_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pp_21105
    · exact pp_21945
    · exact pp_22365
    · exact pp_22995
    · exact pp_23205
    · exact pp_24885
    · exact pp_25935
    · exact pp_26145
    · exact pp_26565
    · exact pp_28035
    · exact pp_28215
    · exact pp_29835
    · exact pp_30555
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

end OMA.OddWeirdW18_W18_AS8

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.OddWeirdW18_W18_AS8.main
