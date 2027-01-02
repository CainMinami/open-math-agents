import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
# Erdős 11 (two_pow_two variant, n % 8 = 1): finite certificate for 1100 < n ≤ 9999

Proves every `n` with `1100 < n ≤ 9999` and `n % 8 = 1` (1,112 cases) can be written as
`k + 2 ^ e` with `k` squarefree and `e ∈ {1, 2, 3, 4}`, tightening the remaining tail
from `1100 < n` to `9999 < n`.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1_H2_R1

private def primesLt100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isSF (k : ℕ) : Bool :=
  Nat.ble 1 k && primesLt100.all (fun p => !(Nat.beq (k % (p * p)) 0))

private theorem small_prime_mem {p : ℕ} (hp : p.Prime) (h : p < 100) : p ∈ primesLt100 := by
  interval_cases p <;> first | decide | (exact absurd hp (by norm_num))

private theorem isSF_sound {k : ℕ} (hk : k < 10000) (h : isSF k = true) : Squarefree k := by
  simp only [isSF, Bool.and_eq_true] at h
  obtain ⟨h1, hall⟩ := h
  have hk1 : 1 ≤ k := Nat.le_of_ble_eq_true h1
  intro x hx
  by_contra hnu
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hx; omega
  have hx1 : x ≠ 1 := by
    intro h1'; subst h1'; exact hnu isUnit_one
  have hx2 : 2 ≤ x := by omega
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hpp : p * p ∣ k := dvd_trans (Nat.mul_dvd_mul hpx hpx) hx
  have hle : p * p ≤ k := Nat.le_of_dvd (by omega) hpp
  have hplt : p < 100 := by nlinarith
  have hc := List.all_eq_true.mp hall p (small_prime_mem hp hplt)
  have hmod : k % (p * p) = 0 := Nat.mod_eq_zero_of_dvd hpp
  simp [hmod] at hc

private def checkOne (n : ℕ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).any (fun e => Nat.ble (2 ^ e) n && isSF (n - 2 ^ e))

private def checkBlock8 (base count : ℕ) : Bool :=
  (List.range count).all (fun i => checkOne (base + 8 * i))

private theorem checkOne_sound {n : ℕ} (hn : n < 10000) (h : checkOne n = true) :
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  obtain ⟨e, _, htest⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at htest
  have hle : 2 ^ e ≤ n := Nat.le_of_ble_eq_true htest.1
  have hsf : Squarefree (n - 2 ^ e) := isSF_sound (Nat.lt_of_le_of_lt (Nat.sub_le n (2 ^ e)) hn) htest.2
  exact ⟨n - 2 ^ e, e, hsf, by omega⟩

private theorem checkBlock8_sound (base count : ℕ) (hmod_base : base % 8 = 1)
    (hhi : base + 8 * count ≤ 10007) (hchk : checkBlock8 base count = true) :
    ∀ n : ℕ, n % 8 = 1 → base ≤ n → n < base + 8 * count →
      ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e := by
  intro n hmod hlo hlt
  let i := (n - base) / 8
  have hi : i ∈ List.range count := List.mem_range.mpr (by dsimp [i]; omega)
  have hn : n = base + 8 * i := by dsimp [i]; omega
  have h1 := List.all_eq_true.mp hchk i hi
  rw [← hn] at h1
  exact checkOne_sound (by omega) h1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_0 : checkBlock8 1105 556 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_1 : checkBlock8 5553 556 = true := by decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 1100 < n → n ≤ 9999 → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 →
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

def H2 : Prop :=
  ∀ n : ℕ, 9999 < n → n % 8 = 1 → 1 < n → n < 2 ^ 50 + 2 ^ 30 →
    ∃ k e : ℕ, Squarefree k ∧ n = k + 2 ^ e

theorem H1_holds : H1 := by
  intro n hlo hhi hmod _ _
  rcases Nat.lt_or_ge n 5553 with h | h
  · exact checkBlock8_sound 1105 556 (by decide) (by decide) cert_0 n hmod (by omega) h
  · exact checkBlock8_sound 5553 556 (by decide) (by decide) cert_1 n hmod h (by omega)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro hA hB n hlo hmod h1 hlt
  rcases le_or_gt n 9999 with hle | hgt
  · exact hA n hlo hle hmod h1 hlt
  · exact hB n hgt hmod h1 hlt

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1_H2_R1_H2_R1
