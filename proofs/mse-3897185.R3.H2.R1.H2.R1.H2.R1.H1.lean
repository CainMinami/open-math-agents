import OMAReductions.R_mse_3897185_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Compositeness certificate for 812 < n ≤ 1624

Proves `¬ Nat.Prime ((n - 1)^n + n)` for all admissible `n` with `812 < n ≤ 1624`.
Uses modular exponentiation for 365 small prime divisors (`d ≤ 2000000`),
explicit witnesses for 121 prime powers `n + 1 = p^k` and `n = 1024 = 4 * 4^4`,
and radix-4 Fermat base-2 witnesses for the remaining 55 cases
(adapting the `powTwoMod` scheme from `proofs/mse-3897185.R3.H2.R1.H2.R1.H1.lean`).
-/

namespace OMA.P_mse_3897185_R3_H2_R1_H2_R1_H2_R1_H1
open Nat (mul_mod)

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m else
      let h := powMod fuel a (e / 2) m
      let sq := (h * h) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private theorem powMod_eq (a m : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powMod fuel a e m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    simp [powMod]
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powMod]
    have hq : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powMod, if_neg hz, ih _ hq]
    have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
      rw [← mul_mod, ← pow_add, two_mul]
    rw [hsq]
    by_cases hev : e % 2 = 0
    · simp only [if_pos hev]
      rw [show 2 * (e / 2) = e by omega]
    · simp only [if_neg hev]
      rw [← mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powTwoMod : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => 1 % n
  | fuel + 1, n, e =>
    if e = 0 then 1 % n else
      let h := powTwoMod fuel n (e / 4)
      let sq := h ^ 2 % n
      (sq ^ 2 * 2 ^ (e % 4)) % n

private theorem powTwoMod_eq (n : ℕ) : ∀ fuel e, e < 4 ^ fuel →
    powTwoMod fuel n e = 2 ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powTwoMod]
    have hq : e / 4 < 4 ^ fuel := by
      rw [pow_succ'] at he
      omega
    have step (x : ℕ) : (x % n) ^ 2 % n = x ^ 2 % n := by
      rw [sq, sq, ← mul_mod]
    simp only [powTwoMod, if_neg hz, ih _ hq, step]
    rw [mul_mod, step, ← mul_mod, ← pow_mul, ← pow_mul, ← pow_add,
      show e / 4 * (2 * 2) + e % 4 = e by omega]

private def checkFermat (n : ℕ) : Bool :=
  let x := (n - 1) ^ n + n
  decide (2 < x ∧ x - 1 < 4 ^ 9000 ∧ powTwoMod 9000 x (x - 1) ≠ 1 % x)

private theorem not_prime_of_checkFermat {n : ℕ} (h : checkFermat n = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  let x := (n - 1) ^ n + n
  unfold checkFermat at h
  dsimp only at h
  obtain ⟨hl, hsize, hne⟩ := of_decide_eq_true h
  intro hp
  have hc : Nat.Coprime 2 x := (Nat.coprime_of_lt_prime (by decide) hl hp).symm
  rw [powTwoMod_eq _ _ _ hsize] at hne
  exact hne (Nat.ModEq.pow_card_sub_one_eq_one hp hc)

private def isPrimeSmall (p : ℕ) : Bool :=
  if p < 2 then false
  else (List.range (Nat.sqrt p + 1)).all (fun d => d < 2 || p % d != 0)

private theorem prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  unfold isPrimeSmall at h
  split at h
  · contradiction
  · rename_i hge
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
    by_cases hle : d ≤ Nat.sqrt p
    · have hmem : d ∈ List.range (Nat.sqrt p + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp h d hmem
      have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [show ¬ (d < 2) by omega, hmod] at hall
    · have hq_gt : 1 < p / d := by
        have := Nat.div_mul_cancel hdvd
        nlinarith
      have hq_le : p / d ≤ Nat.sqrt p := by
        have h1 : Nat.sqrt p + 1 ≤ d := by omega
        have h2 : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
        have h3 : (p / d) * d = p := Nat.div_mul_cancel hdvd
        have h4 : (p / d) * (Nat.sqrt p + 1) ≤ (p / d) * d := Nat.mul_le_mul_left _ h1
        nlinarith
      have hmem : p / d ∈ List.range (Nat.sqrt p + 1) := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp h (p / d) hmem
      have hqdvd : (p / d) ∣ p := Nat.div_dvd_of_dvd hdvd
      have hmod : p % (p / d) = 0 := Nat.mod_eq_zero_of_dvd hqdvd
      simp [show ¬ (p / d < 2) by omega, hmod] at hall

private def fermatList : List ℕ := [816, 855, 870, 885, 891, 892, 912, 916, 921, 942, 979, 988, 1011, 1029, 1039, 1054, 1072, 1074, 1078, 1095, 1120, 1123, 1125, 1129, 1146, 1147, 1155, 1156, 1185, 1188, 1210, 1242, 1254, 1257, 1272, 1287, 1294, 1359, 1396, 1420, 1425, 1431, 1443, 1462, 1479, 1507, 1515, 1516, 1531, 1539, 1551, 1576, 1587, 1588, 1590]

private def checkNonFermat (n : ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  match c with
  | (0, _, _) => decide (n % 3 = 2)
  | (1, p, k) => isPrimeSmall p && decide (0 < k ∧ p ^ k = n + 1)
  | (2, b, _) => decide (n = 4 * b ^ 4)
  | (3, d, _) => decide (1 < d ∧ d < (n - 1) ^ 3 ∧ n < 2 ^ 12 ∧ (powMod 12 (n - 1) n d + n) % d = 0)
  | (4, _, _) => fermatList.elem n
  | _ => false

private def certTable : List (ℕ × ℕ × ℕ) := [
  (3,5,0), (3,17,0), (0,0,0), (4,0,0), (3,31,0), (0,0,0), (3,709,0), (1,821,1), (0,0,0), (1,823,1), (3,7,0), (0,0,0),
  (3,17,0), (1,827,1), (0,0,0), (1,829,1), (3,1657,0), (0,0,0), (3,11,0), (3,17,0), (0,0,0), (3,1667,0), (3,11,0), (0,0,0),
  (3,30491,0), (1,839,1), (0,0,0), (1,29,2), (3,41,0), (0,0,0), (3,5659,0), (3,5,0), (0,0,0), (3,7,0), (3,383,0), (0,0,0),
  (3,1049,0), (3,1699,0), (0,0,0), (1,853,1), (3,5,0), (0,0,0), (4,0,0), (1,857,1), (0,0,0), (1,859,1), (3,47,0), (0,0,0),
  (3,1721,0), (1,863,1), (0,0,0), (3,5,0), (3,7,0), (0,0,0), (3,11,0), (3,38393,0), (0,0,0), (4,0,0), (3,53,0), (0,0,0),
  (3,5,0), (3,13,0), (0,0,0), (1,877,1), (3,29,0), (0,0,0), (3,13,0), (1,881,1), (0,0,0), (1,883,1), (3,11,0), (0,0,0),
  (4,0,0), (1,887,1), (0,0,0), (3,7,0), (3,1777,0), (0,0,0), (4,0,0), (4,0,0), (0,0,0), (3,1787,0), (3,911,0), (0,0,0),
  (3,14563,0), (3,11,0), (0,0,0), (3,241,0), (3,1801,0), (0,0,0), (3,31,0), (3,5,0), (0,0,0), (1,907,1), (3,7,0), (0,0,0),
  (3,3121,0), (1,911,1), (0,0,0), (4,0,0), (3,5,0), (0,0,0), (3,3719,0), (4,0,0), (0,0,0), (1,919,1), (3,5791,0), (0,0,0),
  (4,0,0), (3,59,0), (0,0,0), (3,5,0), (3,17,0), (0,0,0), (3,34159,0), (1,929,1), (0,0,0), (3,7,0), (3,283,0), (0,0,0),
  (3,5,0), (3,199,0), (0,0,0), (1,937,1), (3,1873,0), (0,0,0), (3,23,0), (1,941,1), (0,0,0), (4,0,0), (3,313,0), (0,0,0),
  (3,11,0), (1,947,1), (0,0,0), (3,13,0), (3,7,0), (0,0,0), (3,71,0), (1,953,1), (0,0,0), (3,11,0), (3,29,0), (0,0,0),
  (3,1913,0), (3,37,0), (0,0,0), (1,31,2), (3,17,0), (0,0,0), (3,51913,0), (3,5,0), (0,0,0), (1,967,1), (3,487,0), (0,0,0),
  (3,3089,0), (1,971,1), (0,0,0), (3,7,0), (3,5,0), (0,0,0), (3,207679,0), (1,977,1), (0,0,0), (3,43,0), (4,0,0), (0,0,0),
  (3,677,0), (1,983,1), (0,0,0), (3,5,0), (3,7121,0), (0,0,0), (3,367,0), (4,0,0), (0,0,0), (1,991,1), (3,7,0), (0,0,0),
  (3,5,0), (3,1279,0), (0,0,0), (1,997,1), (3,17,0), (0,0,0), (3,1667,0), (3,11,0), (0,0,0), (3,521,0), (3,6491,0), (0,0,0),
  (3,29,0), (3,23,0), (0,0,0), (1,1009,1), (3,59,0), (0,0,0), (4,0,0), (1,1013,1), (0,0,0), (3,7,0), (3,4129,0), (0,0,0),
  (3,670951,0), (1,1019,1), (0,0,0), (1,1021,1), (3,13,0), (0,0,0), (1,2,10), (2,4,0), (0,0,0), (3,47,0), (3,727,0), (0,0,0),
  (4,0,0), (1,1031,1), (0,0,0), (1,1033,1), (3,5,0), (0,0,0), (3,13,0), (3,19,0), (0,0,0), (1,1039,1), (4,0,0), (0,0,0),
  (3,23,0), (3,2083,0), (0,0,0), (3,5,0), (3,71,0), (0,0,0), (3,607,0), (1,1049,1), (0,0,0), (1,1051,1), (3,11,0), (0,0,0),
  (3,5,0), (4,0,0), (0,0,0), (3,7,0), (3,751,0), (0,0,0), (3,37,0), (1,1061,1), (0,0,0), (1,1063,1), (3,193,0), (0,0,0),
  (3,23,0), (3,2131,0), (0,0,0), (1,1069,1), (3,2137,0), (0,0,0), (3,53,0), (4,0,0), (0,0,0), (4,0,0), (3,7,0), (0,0,0),
  (3,131,0), (4,0,0), (0,0,0), (3,16553,0), (3,2161,0), (0,0,0), (3,1553,0), (3,5,0), (0,0,0), (1,1087,1), (3,11,0), (0,0,0),
  (3,79,0), (1,1091,1), (0,0,0), (1,1093,1), (3,5,0), (0,0,0), (4,0,0), (1,1097,1), (0,0,0), (3,7,0), (3,32479,0), (0,0,0),
  (3,31,0), (1,1103,1), (0,0,0), (3,5,0), (3,47,0), (0,0,0), (3,47,0), (1,1109,1), (0,0,0), (3,11,0), (3,9343,0), (0,0,0),
  (3,5,0), (3,37,0), (0,0,0), (1,1117,1), (3,7,0), (0,0,0), (3,73,0), (4,0,0), (0,0,0), (1,1123,1), (4,0,0), (0,0,0),
  (4,0,0), (3,37,0), (0,0,0), (1,1129,1), (4,0,0), (0,0,0), (3,83,0), (3,244633,0), (0,0,0), (3,2267,0), (3,53,0), (0,0,0),
  (3,2273,0), (3,31,0), (0,0,0), (3,7,0), (3,2281,0), (0,0,0), (3,71,0), (3,5,0), (0,0,0), (4,0,0), (4,0,0), (0,0,0),
  (3,2297,0), (1,1151,1), (0,0,0), (1,1153,1), (3,5,0), (0,0,0), (4,0,0), (4,0,0), (0,0,0), (3,787,0), (3,7,0), (0,0,0),
  (3,11,0), (1,1163,1), (0,0,0), (3,5,0), (3,11,0), (0,0,0), (3,229,0), (3,31,0), (0,0,0), (1,1171,1), (3,593,0), (0,0,0),
  (3,5,0), (3,11,0), (0,0,0), (3,21269,0), (3,13,0), (0,0,0), (3,17,0), (1,1181,1), (0,0,0), (3,7,0), (3,11471,0), (0,0,0),
  (4,0,0), (1,1187,1), (0,0,0), (4,0,0), (3,2377,0), (0,0,0), (3,13,0), (1,1193,1), (0,0,0), (3,29,0), (3,59,0), (0,0,0),
  (3,11,0), (3,389369,0), (0,0,0), (1,1201,1), (3,7,0), (0,0,0), (3,373,0), (3,5,0), (0,0,0), (3,127,0), (3,19,0), (0,0,0),
  (3,2417,0), (4,0,0), (0,0,0), (1,1213,1), (3,5,0), (0,0,0), (3,19,0), (1,1217,1), (0,0,0), (3,197,0), (3,17,0), (0,0,0),
  (3,2441,0), (1,1223,1), (0,0,0), (3,5,0), (3,56701,0), (0,0,0), (3,1279,0), (1,1229,1), (0,0,0), (1,1231,1), (3,383,0), (0,0,0),
  (3,5,0), (3,2467,0), (0,0,0), (1,1237,1), (3,2473,0), (0,0,0), (3,916913,0), (3,17,0), (0,0,0), (4,0,0), (3,7,0), (0,0,0),
  (3,10267,0), (3,43,0), (0,0,0), (1,1249,1), (3,197,0), (0,0,0), (3,43,0), (3,97,0), (0,0,0), (4,0,0), (3,7477,0), (0,0,0),
  (4,0,0), (1,1259,1), (0,0,0), (3,13,0), (3,2521,0), (0,0,0), (3,157,0), (3,5,0), (0,0,0), (3,7,0), (3,22051,0), (0,0,0),
  (3,17,0), (3,31,0), (0,0,0), (4,0,0), (3,5,0), (0,0,0), (3,11,0), (1,1277,1), (0,0,0), (1,1279,1), (3,29,0), (0,0,0),
  (3,23,0), (1,1283,1), (0,0,0), (3,5,0), (3,7,0), (0,0,0), (4,0,0), (1,1289,1), (0,0,0), (1,1291,1), (3,311,0), (0,0,0),
  (3,5,0), (4,0,0), (0,0,0), (1,1297,1), (3,2593,0), (0,0,0), (3,29,0), (1,1301,1), (0,0,0), (1,1303,1), (3,107,0), (0,0,0),
  (3,281,0), (1,1307,1), (0,0,0), (3,7,0), (3,2617,0), (0,0,0), (3,197,0), (3,53,0), (0,0,0), (3,53,0), (3,5113,0), (0,0,0),
  (3,2633,0), (1,1319,1), (0,0,0), (1,1321,1), (3,97,0), (0,0,0), (3,11,0), (3,5,0), (0,0,0), (1,1327,1), (3,7,0), (0,0,0),
  (3,2069,0), (1,11,3), (0,0,0), (3,11279,0), (3,5,0), (0,0,0), (3,439,0), (3,137,0), (0,0,0), (3,11,0), (3,71,0), (0,0,0),
  (3,109,0), (3,13,0), (0,0,0), (3,5,0), (3,47,0), (0,0,0), (3,13,0), (3,137,0), (0,0,0), (3,7,0), (3,73,0), (0,0,0),
  (3,5,0), (3,2707,0), (0,0,0), (3,17,0), (3,1997,0), (0,0,0), (4,0,0), (1,1361,1), (0,0,0), (3,66463,0), (3,257,0), (0,0,0),
  (3,2729,0), (1,1367,1), (0,0,0), (1,37,2), (3,7,0), (0,0,0), (3,23,0), (1,1373,1), (0,0,0), (3,109,0), (3,32423,0), (0,0,0),
  (3,2753,0), (3,19,0), (0,0,0), (1,1381,1), (3,11,0), (0,0,0), (3,12841,0), (3,5,0), (0,0,0), (3,19,0), (3,101,0), (0,0,0),
  (3,2777,0), (3,19,0), (0,0,0), (3,7,0), (3,5,0), (0,0,0), (3,127,0), (4,0,0), (0,0,0), (1,1399,1), (3,59,0), (0,0,0),
  (3,2801,0), (3,2803,0), (0,0,0), (3,5,0), (3,53,0), (0,0,0), (3,307,0), (1,1409,1), (0,0,0), (3,2819,0), (3,7,0), (0,0,0),
  (3,5,0), (3,233,0), (0,0,0), (3,13,0), (3,11,0), (0,0,0), (3,599,0), (4,0,0), (0,0,0), (1,1423,1), (3,229,0), (0,0,0),
  (4,0,0), (1,1427,1), (0,0,0), (1,1429,1), (3,211,0), (0,0,0), (4,0,0), (1,1433,1), (0,0,0), (3,7,0), (3,107,0), (0,0,0),
  (3,383,0), (1,1439,1), (0,0,0), (3,11,0), (3,3557,0), (0,0,0), (4,0,0), (3,5,0), (0,0,0), (1,1447,1), (3,2833,0), (0,0,0),
  (3,2897,0), (1,1451,1), (0,0,0), (1,1453,1), (3,5,0), (0,0,0), (3,19,0), (3,73,0), (0,0,0), (1,1459,1), (3,167,0), (0,0,0),
  (3,107,0), (4,0,0), (0,0,0), (3,5,0), (3,137,0), (0,0,0), (3,227,0), (3,73,0), (0,0,0), (1,1471,1), (3,107,0), (0,0,0),
  (3,5,0), (3,2671,0), (0,0,0), (3,7,0), (3,23,0), (0,0,0), (4,0,0), (1,1481,1), (0,0,0), (1,1483,1), (3,287191,0), (0,0,0),
  (3,773,0), (1,1487,1), (0,0,0), (1,1489,1), (3,13,0), (0,0,0), (3,11,0), (1,1493,1), (0,0,0), (3,35963,0), (3,7,0), (0,0,0),
  (3,1022033,0), (1,1499,1), (0,0,0), (3,1039,0), (3,107,0), (0,0,0), (3,13,0), (3,5,0), (0,0,0), (3,3011,0), (4,0,0), (0,0,0),
  (3,73,0), (1,1511,1), (0,0,0), (3,17,0), (3,5,0), (0,0,0), (4,0,0), (4,0,0), (0,0,0), (3,7,0), (3,419,0), (0,0,0),
  (3,3041,0), (1,1523,1), (0,0,0), (3,5,0), (3,47,0), (0,0,0), (3,11,0), (3,193,0), (0,0,0), (1,1531,1), (4,0,0), (0,0,0),
  (3,5,0), (3,61,0), (0,0,0), (3,269,0), (3,7,0), (0,0,0), (4,0,0), (3,23,0), (0,0,0), (1,1543,1), (3,11,0), (0,0,0),
  (3,109,0), (3,11,0), (0,0,0), (1,1549,1), (3,19,0), (0,0,0), (4,0,0), (1,1553,1), (0,0,0), (3,179,0), (3,83,0), (0,0,0),
  (3,19,0), (1,1559,1), (0,0,0), (3,7,0), (3,3121,0), (0,0,0), (3,61,0), (3,5,0), (0,0,0), (1,1567,1), (3,127,0), (0,0,0),
  (3,103,0), (1,1571,1), (0,0,0), (3,13,0), (3,5,0), (0,0,0), (3,376351,0), (4,0,0), (0,0,0), (1,1579,1), (3,7,0), (0,0,0),
  (3,4691,0), (1,1583,1), (0,0,0), (3,5,0), (3,41,0), (0,0,0), (4,0,0), (4,0,0), (0,0,0), (4,0,0), (3,71,0), (0,0,0),
  (3,5,0), (3,131,0), (0,0,0), (1,1597,1), (3,140831,0), (0,0,0), (3,1016153,0), (1,1601,1), (0,0,0), (3,7,0), (3,47,0), (0,0,0),
  (3,11,0), (1,1607,1), (0,0,0), (1,1609,1), (3,3217,0), (0,0,0), (3,239,0), (1,1613,1), (0,0,0), (3,11,0), (3,353,0), (0,0,0),
  (3,211,0), (1,1619,1), (0,0,0), (1,1621,1), (3,7,0), (0,0,0), (3,1163,0), (3,5,0)
]

private def checkTable : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, c :: cs => checkNonFermat n c && checkTable (n + 1) cs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma table_ok : checkTable 813 certTable = true := by decide +kernel

private lemma table_len : certTable.length = 812 := by decide +kernel

private lemma checkTable_get : ∀ (start : ℕ) (l : List (ℕ × ℕ × ℕ)),
    checkTable start l = true →
    ∀ (i : ℕ) (hi : i < l.length), checkNonFermat (start + i) l[i] = true := by
  intro start l
  induction l generalizing start with
  | nil => intro _ i hi; simp at hi
  | cons c cs ih =>
    intro h i hi
    simp only [checkTable, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have hj : j < cs.length := by simpa using hi
      have hres := ih (start + 1) h.2 j hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hres

private def checkFermatList (l : List ℕ) : Bool := l.all checkFermat

private lemma checkFermatList_append (l₁ l₂ : List ℕ)
    (h₁ : checkFermatList l₁ = true) (h₂ : checkFermatList l₂ = true) :
    checkFermatList (l₁ ++ l₂) = true := by
  simp only [checkFermatList, List.all_append, Bool.and_eq_true]
  exact ⟨h₁, h₂⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_0 : checkFermatList [816, 855, 870, 885, 891] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_1 : checkFermatList [892, 912, 916, 921, 942] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_2 : checkFermatList [979, 988, 1011, 1029, 1039] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_3 : checkFermatList [1054, 1072, 1074, 1078, 1095] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_4 : checkFermatList [1120, 1123, 1125, 1129, 1146] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_5 : checkFermatList [1147, 1155, 1156, 1185, 1188] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_6 : checkFermatList [1210, 1242, 1254, 1257, 1272] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_7 : checkFermatList [1287, 1294, 1359, 1396, 1420] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_8 : checkFermatList [1425, 1431, 1443, 1462, 1479] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_9 : checkFermatList [1507, 1515, 1516, 1531, 1539] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma fermat_chunk_10 : checkFermatList [1551, 1576, 1587, 1588, 1590] = true := by decide +kernel

private lemma fermatList_ok : checkFermatList fermatList = true := by
  have h : fermatList = [816, 855, 870, 885, 891] ++ ([892, 912, 916, 921, 942] ++ ([979, 988, 1011, 1029, 1039] ++ ([1054, 1072, 1074, 1078, 1095] ++ ([1120, 1123, 1125, 1129, 1146] ++ ([1147, 1155, 1156, 1185, 1188] ++ ([1210, 1242, 1254, 1257, 1272] ++ ([1287, 1294, 1359, 1396, 1420] ++ ([1425, 1431, 1443, 1462, 1479] ++ ([1507, 1515, 1516, 1531, 1539] ++ ([1551, 1576, 1587, 1588, 1590])))))))))) := by decide +kernel
  rw [h]
  exact checkFermatList_append _ _ fermat_chunk_0 (checkFermatList_append _ _ fermat_chunk_1 (checkFermatList_append _ _ fermat_chunk_2 (checkFermatList_append _ _ fermat_chunk_3 (checkFermatList_append _ _ fermat_chunk_4 (checkFermatList_append _ _ fermat_chunk_5 (checkFermatList_append _ _ fermat_chunk_6 (checkFermatList_append _ _ fermat_chunk_7 (checkFermatList_append _ _ fermat_chunk_8 (checkFermatList_append _ _ fermat_chunk_9 (fermat_chunk_10))))))))))

private theorem prove_H1 :
    ∀ n : ℕ, 812 < n → n ≤ 1624 → n % 3 ≠ 2 → ¬ IsPrimePow (n + 1) →
      (∀ y r : ℕ, 1 < r → Odd r → r ∣ n → y ^ r ≠ n) →
      (∀ b : ℕ, n ≠ 4 * b ^ 4) → ¬ Nat.Prime ((n - 1)^n + n) := by
  intro n hlo hhi hmod3 hpp _ h4b4
  have hi : n - 813 < certTable.length := by rw [table_len]; omega
  have hchk := checkTable_get 813 certTable table_ok (n - 813) hi
  rw [show 813 + (n - 813) = n by omega] at hchk
  rcases hEq : certTable[n - 813] with ⟨tag, a, b⟩
  rw [hEq] at hchk
  match tag with
  | 0 =>
    simp only [checkNonFermat, decide_eq_true_eq] at hchk
    exact (hmod3 hchk).elim
  | 1 =>
    simp only [checkNonFermat, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exfalso
    apply hpp
    rw [isPrimePow_def]
    exact ⟨a, b, Nat.prime_iff.mp (prime_of_isPrimeSmall hchk.1), hchk.2.1, hchk.2.2⟩
  | 2 =>
    simp only [checkNonFermat, decide_eq_true_eq] at hchk
    exact (h4b4 a hchk).elim
  | 3 =>
    simp only [checkNonFermat, decide_eq_true_eq] at hchk
    obtain ⟨hd1, hdlt, hn12, hmod⟩ := hchk
    rw [powMod_eq (n - 1) a 12 n hn12] at hmod
    have hdvd : a ∣ (n - 1) ^ n + n := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod] at hmod ⊢
      rw [Nat.mod_mod] at hmod
      exact hmod
    have hlt_x : a < (n - 1) ^ n + n := by
      have hpow : (n - 1) ^ 3 ≤ (n - 1) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.not_prime_of_dvd_of_lt hdvd hd1 hlt_x
  | 4 =>
    have hmem : n ∈ fermatList := by simpa [checkNonFermat] using hchk
    exact not_prime_of_checkFermat (List.all_eq_true.mp fermatList_ok n hmem)
  | _ + 5 =>
    simp [checkNonFermat] at hchk

end OMA.P_mse_3897185_R3_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3897185_R3_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mse_3897185_R3_H2_R1_H2_R1_H2_R1_H1.prove_H1
