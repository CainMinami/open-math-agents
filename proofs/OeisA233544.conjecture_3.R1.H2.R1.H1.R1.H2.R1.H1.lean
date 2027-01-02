import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA233544.conjecture_3.R1.H2.R1.H1.R1.H1`

We prove that for every even integer `n` with `701 < n ≤ 1402`, there exist positive integers
`k, r` with `k ∈ {r^2, 2*r^2}` and `k + 2 < n` such that `σ 1 k + φ(n - k)^2` is prime.
We certify explicit witnesses `(k, r)` for all 351 even integers `n = 702, 704, …, 1402`
using verified computable implementations of `σ 1`, `Nat.totient`, and trial division up to `1399`
(covering all values `< 1400^2 = 1960000`).
-/

namespace OeisA233544Proof

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def sigLoop (k : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => sigLoop k d (if (d + 1) ∣ k then acc + (d + 1) else acc)

private def sigFast (k : ℕ) : ℕ := sigLoop k k 0

private lemma sigLoop_eq (k : ℕ) : ∀ m acc : ℕ,
    sigLoop k m acc = acc + ∑ d ∈ (Finset.Icc 1 m).filter (· ∣ k), d
  | 0, acc => by simp [sigLoop]
  | m + 1, acc => by
    rw [sigLoop, sigLoop_eq k m]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.filter_insert]
    split_ifs with hd
    · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
      omega
    · rfl

private lemma sigFast_eq {k : ℕ} (hk : 0 < k) : sigFast k = σ 1 k := by
  rw [sigFast, sigLoop_eq, zero_add, ArithmeticFunction.sigma_apply]
  have hset : (Finset.Icc 1 k).filter (· ∣ k) = k.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, hk.ne'⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩
  rw [hset]
  simp

private def phiLoop (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc => phiLoop m d (if Nat.gcd m d == 1 then acc + 1 else acc)

private def phiFast (m : ℕ) : ℕ := phiLoop m m 0

private lemma phiLoop_eq (m : ℕ) : ∀ k acc : ℕ,
    phiLoop m k acc = acc + ((Finset.range k).filter m.Coprime).card
  | 0, acc => by simp [phiLoop]
  | k + 1, acc => by
    rw [phiLoop, phiLoop_eq m k, Finset.range_add_one, Finset.filter_insert]
    have hnotmem : k ∉ Finset.range k := by simp
    have hcop : (Nat.gcd m k == 1) = true ↔ m.Coprime k := by
      simp [Nat.Coprime]
    by_cases hc : m.Coprime k
    · have hbeq : (Nat.gcd m k == 1) = true := hcop.mpr hc
      rw [if_pos hbeq, if_pos hc,
        Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1)]
      omega
    · have hbeq : (Nat.gcd m k == 1) = false := Bool.eq_false_iff.mpr (mt hcop.mp hc)
      rw [if_neg (by simp [hbeq]), if_neg hc]

private lemma phiFast_eq (m : ℕ) : phiFast m = m.totient := by
  rw [phiFast, phiLoop_eq, zero_add, Nat.totient]

private def noOddDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => if p % d == 0 then false else noOddDivFrom p (d + 2) fuel

private lemma noOddDivFrom_spec (p : ℕ) : ∀ d fuel : ℕ,
    noOddDivFrom p d fuel = true → ∀ j < fuel, ¬ (d + 2 * j) ∣ p
  | _, 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d, fuel + 1, h, 0, _ => by
    simp only [noOddDivFrom] at h
    intro hd
    simp only [Nat.mul_zero, Nat.add_zero] at hd
    have hmod : (p % d == 0) = true := by simp [Nat.dvd_iff_mod_eq_zero.mp hd]
    simp [hmod] at h
  | d, fuel + 1, h, j + 1, hj => by
    simp only [noOddDivFrom] at h
    cases hm : (p % d == 0) <;> simp [hm] at h
    have heq : d + 2 * (j + 1) = d + 2 + 2 * j := by omega
    rw [heq]
    exact noOddDivFrom_spec p (d + 2) fuel h j (by omega)

private lemma prime_of_check {p : ℕ} (hp2 : 2 ≤ p) (hlt : p < 1400 ^ 2)
    (hodd : p % 2 ≠ 0) (hnd : noOddDivFrom p 3 699 = true) : Nat.Prime p := by
  by_contra hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_prime : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
  have hmf_ge2 : 2 ≤ p.minFac := hmf_prime.two_le
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < 1400 := by nlinarith
  have hmf_odd : p.minFac % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ p.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    exact hodd (Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h2dvd hmf_dvd))
  have hj : (p.minFac - 3) / 2 < 699 := by omega
  have hnotdvd := noOddDivFrom_spec p 3 699 hnd ((p.minFac - 3) / 2) hj
  have heq : 3 + 2 * ((p.minFac - 3) / 2) = p.minFac := by omega
  rw [heq] at hnotdvd
  exact hnotdvd hmf_dvd

private def checkEntry (n k r : ℕ) : Bool :=
  decide (0 < r) && (decide (k = r ^ 2) || decide (k = 2 * r ^ 2)) && decide (k + 2 < n) &&
  let p := sigFast k + (phiFast (n - k)) ^ 2
  decide (2 ≤ p) && decide (p < 1400 ^ 2) && (p % 2 != 0) && noOddDivFrom p 3 699

private lemma checkEntry_spec {n k r : ℕ} (h : checkEntry n k r = true) :
    0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
    Nat.Prime (σ 1 k + (n - k).totient ^ 2) := by
  simp only [checkEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hr, hkr⟩, hkn⟩, ⟨⟨⟨hp2, hplt⟩, hpodd⟩, hpnd⟩⟩
  have hkpos : 0 < k := by
    rcases hkr with rfl | rfl <;> positivity
  have hp_eq : sigFast k + (phiFast (n - k)) ^ 2 = σ 1 k + (n - k).totient ^ 2 := by
    rw [sigFast_eq hkpos, phiFast_eq]
  refine ⟨hr, hkr, hkn, ?_⟩
  rw [← hp_eq]
  exact prime_of_check hp2 hplt hpodd hpnd

private def checkList (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, r) :: rest => checkEntry n k r && checkList (n + 2) rest

private lemma checkList_spec : ∀ (n : ℕ) (l : List (ℕ × ℕ)),
    checkList n l = true → ∀ i < l.length, ∃ k r, checkEntry (n + 2 * i) k r = true
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n, (k, r) :: rest, h, 0, _ => by
    simp only [checkList, Bool.and_eq_true] at h
    exact ⟨k, r, by simpa using h.1⟩
  | n, (_, _) :: rest, h, i + 1, hi => by
    simp only [checkList, Bool.and_eq_true] at h
    have ⟨k', r', h'⟩ := checkList_spec (n + 2) rest h.2 i (by simpa using hi)
    exact ⟨k', r', by convert h' using 2; omega⟩

private def wA : List (ℕ × ℕ) := [
  (1, 1), (16, 4), (4, 2), (4, 2), (4, 2), (4, 2), (72, 6), (4, 2),
  (2, 1), (4, 2), (32, 4), (4, 2), (25, 5), (4, 2), (4, 2), (100, 10),
  (9, 3), (18, 3), (4, 2), (4, 2), (50, 5), (9, 3), (49, 7), (25, 5),
  (1, 1), (1, 1), (2, 1), (4, 2), (32, 4), (1, 1), (1, 1), (64, 8),
  (1, 1), (1, 1), (2, 1), (4, 2), (25, 5), (8, 2), (25, 5), (81, 9),
  (1, 1), (4, 2), (4, 2), (16, 4), (4, 2), (16, 4), (49, 7), (9, 3),
  (4, 2), (4, 2), (4, 2), (4, 2), (9, 3), (1, 1), (4, 2), (36, 6),
  (4, 2), (81, 9), (2, 1), (4, 2), (4, 2), (4, 2), (1, 1), (1, 1),
  (8, 2), (25, 5), (36, 6), (9, 3), (8, 2), (4, 2), (81, 9), (4, 2),
  (36, 6), (9, 3), (2, 1), (9, 3), (4, 2), (18, 3), (2, 1), (16, 4),
  (16, 4), (2, 1), (9, 3), (1, 1), (1, 1), (4, 2), (1, 1), (9, 3)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 500000 in
private lemma wA_ok : checkList 702 wA = true := by
  decide +kernel
private def wB : List (ℕ × ℕ) := [
  (4, 2), (1, 1), (100, 10), (4, 2), (1, 1), (72, 6), (100, 10), (81, 9),
  (4, 2), (64, 8), (4, 2), (16, 4), (8, 2), (25, 5), (144, 12), (1, 1),
  (4, 2), (1, 1), (98, 7), (8, 2), (1, 1), (36, 6), (16, 4), (4, 2),
  (32, 4), (25, 5), (9, 3), (9, 3), (49, 7), (9, 3), (1, 1), (18, 3),
  (2, 1), (4, 2), (144, 12), (1, 1), (1, 1), (50, 5), (4, 2), (1, 1),
  (9, 3), (1, 1), (1, 1), (1, 1), (9, 3), (1, 1), (1, 1), (4, 2),
  (64, 8), (18, 3), (50, 5), (9, 3), (50, 5), (49, 7), (1, 1), (4, 2),
  (100, 10), (16, 4), (50, 5), (16, 4), (16, 4), (18, 3), (64, 8), (8, 2),
  (50, 5), (1, 1), (16, 4), (81, 9), (2, 1), (4, 2), (121, 11), (2, 1),
  (2, 1), (4, 2), (2, 1), (1, 1), (2, 1), (4, 2), (4, 2), (50, 5),
  (1, 1), (36, 6), (4, 2), (32, 4), (4, 2), (1, 1), (32, 4), (4, 2)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 500000 in
private lemma wB_ok : checkList 878 wB = true := by
  decide +kernel
private def wC : List (ℕ × ℕ) := [
  (2, 1), (4, 2), (72, 6), (1, 1), (1, 1), (9, 3), (9, 3), (1, 1),
  (16, 4), (1, 1), (9, 3), (2, 1), (1, 1), (32, 4), (8, 2), (9, 3),
  (16, 4), (50, 5), (2, 1), (4, 2), (16, 4), (1, 1), (1, 1), (1, 1),
  (4, 2), (8, 2), (9, 3), (4, 2), (4, 2), (9, 3), (16, 4), (16, 4),
  (16, 4), (4, 2), (25, 5), (64, 8), (2, 1), (9, 3), (2, 1), (4, 2),
  (16, 4), (4, 2), (2, 1), (2, 1), (4, 2), (18, 3), (18, 3), (1, 1),
  (1, 1), (1, 1), (4, 2), (9, 3), (16, 4), (1, 1), (100, 10), (8, 2),
  (81, 9), (9, 3), (4, 2), (9, 3), (1, 1), (1, 1), (1, 1), (1, 1),
  (8, 2), (1, 1), (450, 15), (16, 4), (100, 10), (4, 2), (36, 6), (9, 3),
  (4, 2), (1, 1), (4, 2), (4, 2), (1, 1), (9, 3), (4, 2), (2, 1),
  (4, 2), (50, 5), (4, 2), (1, 1), (64, 8), (50, 5), (36, 6), (1, 1)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 500000 in
private lemma wC_ok : checkList 1054 wC = true := by
  decide +kernel
private def wD : List (ℕ × ℕ) := [
  (32, 4), (50, 5), (1, 1), (1, 1), (9, 3), (1, 1), (32, 4), (9, 3),
  (2, 1), (1, 1), (25, 5), (81, 9), (4, 2), (9, 3), (4, 2), (36, 6),
  (9, 3), (16, 4), (16, 4), (1, 1), (16, 4), (9, 3), (2, 1), (8, 2),
  (1, 1), (121, 11), (2, 1), (4, 2), (2, 1), (16, 4), (4, 2), (1, 1),
  (1, 1), (1, 1), (9, 3), (1, 1), (8, 2), (9, 3), (4, 2), (1, 1),
  (1, 1), (25, 5), (4, 2), (16, 4), (16, 4), (128, 8), (1, 1), (4, 2),
  (8, 2), (162, 9), (9, 3), (1, 1), (36, 6), (1, 1), (1, 1), (4, 2),
  (16, 4), (8, 2), (4, 2), (36, 6), (25, 5), (25, 5), (4, 2), (1, 1),
  (1, 1), (16, 4), (2, 1), (4, 2), (1, 1), (1, 1), (8, 2), (9, 3),
  (4, 2), (121, 11), (1, 1), (1, 1), (98, 7), (1, 1), (4, 2), (4, 2),
  (4, 2), (4, 2), (9, 3), (8, 2), (32, 4), (36, 6), (18, 3)
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 500000 in
private lemma wD_ok : checkList 1230 wD = true := by
  decide +kernel

end OeisA233544Proof

theorem OMA.solution : OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  rcases heven with ⟨m, hm⟩
  by_cases hA : n ≤ 876
  · have hi : (n - 702) / 2 < OeisA233544Proof.wA.length := by
      change (n - 702) / 2 < 88
      omega
    have ⟨k, r, hkr⟩ :=
      OeisA233544Proof.checkList_spec 702 OeisA233544Proof.wA
        OeisA233544Proof.wA_ok ((n - 702) / 2) hi
    have hn : 702 + 2 * ((n - 702) / 2) = n := by omega
    rw [hn] at hkr
    rcases OeisA233544Proof.checkEntry_spec hkr with ⟨hr, hform, hkn, hprime⟩
    exact ⟨k, r, hr, hform, hkn, fun _ _ => hprime⟩
  · have hA' : 876 < n := by omega
    by_cases hB : n ≤ 1052
    · have hi : (n - 878) / 2 < OeisA233544Proof.wB.length := by
        change (n - 878) / 2 < 88
        omega
      have ⟨k, r, hkr⟩ :=
        OeisA233544Proof.checkList_spec 878 OeisA233544Proof.wB
          OeisA233544Proof.wB_ok ((n - 878) / 2) hi
      have hn : 878 + 2 * ((n - 878) / 2) = n := by omega
      rw [hn] at hkr
      rcases OeisA233544Proof.checkEntry_spec hkr with ⟨hr, hform, hkn, hprime⟩
      exact ⟨k, r, hr, hform, hkn, fun _ _ => hprime⟩
    · have hB' : 1052 < n := by omega
      by_cases hC : n ≤ 1228
      · have hi : (n - 1054) / 2 < OeisA233544Proof.wC.length := by
          change (n - 1054) / 2 < 88
          omega
        have ⟨k, r, hkr⟩ :=
          OeisA233544Proof.checkList_spec 1054 OeisA233544Proof.wC
            OeisA233544Proof.wC_ok ((n - 1054) / 2) hi
        have hn : 1054 + 2 * ((n - 1054) / 2) = n := by omega
        rw [hn] at hkr
        rcases OeisA233544Proof.checkEntry_spec hkr with ⟨hr, hform, hkn, hprime⟩
        exact ⟨k, r, hr, hform, hkn, fun _ _ => hprime⟩
      · have hC' : 1228 < n := by omega
        have hi : (n - 1230) / 2 < OeisA233544Proof.wD.length := by
          change (n - 1230) / 2 < 87
          omega
        have ⟨k, r, hkr⟩ :=
          OeisA233544Proof.checkList_spec 1230 OeisA233544Proof.wD
            OeisA233544Proof.wD_ok ((n - 1230) / 2) hi
        have hn : 1230 + 2 * ((n - 1230) / 2) = n := by omega
        rw [hn] at hkr
        rcases OeisA233544Proof.checkEntry_spec hkr with ⟨hr, hform, hkn, hprime⟩
        exact ⟨k, r, hr, hform, hkn, fun _ _ => hprime⟩
