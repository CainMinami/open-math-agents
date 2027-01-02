import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1
import Mathlib

/-!
# Erdős 11 (not_four_dvd variant): finite certificate for 1249 < n ≤ 9999

Proves every odd integer `n` with `1249 < n ≤ 9999` (4,375 cases) can be written as
`k + 2 ^ l` with `k` squarefree and `l ∈ {1, 2, 3, 4}`, tightening the remaining tail
from `1249 < n` to `9999 < n`.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1_H2_R1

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

private def checkOdd (n : ℕ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).any (fun l => Nat.ble (2 ^ l) n && isSF (n - 2 ^ l))

private def checkBlock (base count : ℕ) : Bool :=
  (List.range count).all (fun i => checkOdd (base + 2 * i))

private theorem checkOdd_sound {n : ℕ} (hn : n < 10000) (h : checkOdd n = true) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨l, _, htest⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at htest
  have hle : 2 ^ l ≤ n := Nat.le_of_ble_eq_true htest.1
  have hsf : Squarefree (n - 2 ^ l) := isSF_sound (Nat.lt_of_le_of_lt (Nat.sub_le n (2 ^ l)) hn) htest.2
  exact ⟨n - 2 ^ l, l, hsf, by omega⟩

private theorem checkBlock_sound (base count : ℕ) (hodd_base : Odd base)
    (hhi : base + 2 * count ≤ 10001) (hchk : checkBlock base count = true) :
    ∀ n : ℕ, Odd n → base ≤ n → n < base + 2 * count →
      ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  intro n hodd hlo hlt
  obtain ⟨kb, hkb⟩ := hodd_base
  obtain ⟨kn, hkn⟩ := hodd
  let i := kn - kb
  have hi : i ∈ List.range count := List.mem_range.mpr (by dsimp [i]; omega)
  have hn : n = base + 2 * i := by dsimp [i]; omega
  have h1 := List.all_eq_true.mp hchk i hi
  rw [← hn] at h1
  exact checkOdd_sound (by omega) h1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_0 : checkBlock 1251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_1 : checkBlock 2251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_2 : checkBlock 3251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_3 : checkBlock 4251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_4 : checkBlock 5251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_5 : checkBlock 6251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_6 : checkBlock 7251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_7 : checkBlock 8251 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_8 : checkBlock 9251 375 = true := by decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 1249 < n → n ≤ 9999 → Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop :=
  ∀ n : ℕ, 9999 < n → Odd n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem H1_holds : H1 := by
  intro n hlo hhi hodd
  have hodd_mod := Nat.odd_iff.mp hodd
  rcases Nat.lt_or_ge n 2251 with h | h
  · exact checkBlock_sound 1251 500 ⟨625, rfl⟩ (by decide) cert_0 n hodd (by omega) h
  rcases Nat.lt_or_ge n 3251 with h | h
  · exact checkBlock_sound 2251 500 ⟨1125, rfl⟩ (by decide) cert_1 n hodd (by omega) h
  rcases Nat.lt_or_ge n 4251 with h | h
  · exact checkBlock_sound 3251 500 ⟨1625, rfl⟩ (by decide) cert_2 n hodd (by omega) h
  rcases Nat.lt_or_ge n 5251 with h | h
  · exact checkBlock_sound 4251 500 ⟨2125, rfl⟩ (by decide) cert_3 n hodd (by omega) h
  rcases Nat.lt_or_ge n 6251 with h | h
  · exact checkBlock_sound 5251 500 ⟨2625, rfl⟩ (by decide) cert_4 n hodd (by omega) h
  rcases Nat.lt_or_ge n 7251 with h | h
  · exact checkBlock_sound 6251 500 ⟨3125, rfl⟩ (by decide) cert_5 n hodd (by omega) h
  rcases Nat.lt_or_ge n 8251 with h | h
  · exact checkBlock_sound 7251 500 ⟨3625, rfl⟩ (by decide) cert_6 n hodd (by omega) h
  rcases Nat.lt_or_ge n 9251 with h | h
  · exact checkBlock_sound 8251 500 ⟨4125, rfl⟩ (by decide) cert_7 n hodd (by omega) h
  exact checkBlock_sound 9251 375 ⟨4625, rfl⟩ (by decide) cert_8 n hodd h (by omega)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1.H2 := by
  intro hA hB n hlo hodd
  rcases le_or_gt n 9999 with hle | hgt
  · exact hA n hlo hle hodd
  · exact hB n hgt hodd

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1_H2_R1
