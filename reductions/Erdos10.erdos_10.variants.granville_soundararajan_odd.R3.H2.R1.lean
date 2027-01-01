import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3
import Mathlib

/-!
# Erdős 10 (Granville-Soundararajan odd variant): finite certificate for 1001 ≤ n ≤ 9999

Proves every odd integer `n` with `1001 ≤ n ≤ 9999` (4,500 cases) is the sum of a prime
and at most two powers of two (hence in `Erdos10.sumPrimeAndTwoPows 3`), tightening the
remaining tail from `1001 ≤ n` to `10001 ≤ n`.
-/

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3_H2_R1

private def primesLt100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isP (m : ℕ) : Bool :=
  Nat.ble 2 m && primesLt100.all (fun p => Nat.ble m p || !(Nat.beq (m % p) 0))

private theorem small_prime_mem {p : ℕ} (hp : p.Prime) (h : p < 100) : p ∈ primesLt100 := by
  interval_cases p <;> first | decide | (exact absurd hp (by norm_num))

private theorem isP_sound {m : ℕ} (hm : m < 10000) (h : isP m = true) : m.Prime := by
  simp only [isP, Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have h2 : 2 ≤ m := Nat.le_of_ble_eq_true h2
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : m.minFac < 100 := by nlinarith
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hc := List.all_eq_true.mp hall _ (small_prime_mem hq hlt)
  rcases (Bool.or_eq_true _ _).mp hc with hc | hc
  · have hle := Nat.le_of_ble_eq_true hc
    have hmul := Nat.mul_le_mul_left m.minFac hq.two_le
    rw [pow_two] at hsq
    have := hq.two_le
    omega
  · have hz : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
    simp [hz] at hc

private def cands : List (List ℕ) :=
  [] :: ((List.range 13).map (fun e => [e + 1]) ++
    [[3, 10], [1, 8], [2, 9], [4, 6], [2, 11], [6, 10], [1, 6]])

private def checkOdd (n : ℕ) : Bool :=
  cands.any (fun es => isP (n - (es.map (fun e => 2 ^ e)).sum))

private def checkBlock (base count : ℕ) : Bool :=
  (List.range count).all (fun i => checkOdd (base + 2 * i))

private theorem cands_len_le_two {es : List ℕ} (hes : es ∈ cands) : es.length ≤ 2 := by
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hes
  rcases hes with rfl | ⟨e, -, rfl⟩ | h
  · decide
  · simp
  · simp only [List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem checkOdd_sound {n : ℕ} (hn : n < 10000) (h : checkOdd n = true) :
    n ∈ Erdos10.sumPrimeAndTwoPows 2 := by
  obtain ⟨es, hes, htest⟩ := List.any_eq_true.mp h
  have hcard : es.length ≤ 2 := cands_len_le_two hes
  have hp : Nat.Prime (n - (es.map (fun e => 2 ^ e)).sum) :=
    isP_sound (by omega) htest
  have hle := hp.two_le
  have hsum : n - (es.map (fun e => 2 ^ e)).sum + (es.map (fun e => 2 ^ e)).sum = n := by omega
  exact ⟨_, (es : Multiset ℕ), hp, by simpa using hcard, by simpa using hsum⟩

private theorem checkBlock_sound (base count : ℕ) (hodd_base : Odd base)
    (hhi : base + 2 * count ≤ 10001) (hchk : checkBlock base count = true) :
    ∀ n : ℕ, Odd n → base ≤ n → n < base + 2 * count → n ∈ Erdos10.sumPrimeAndTwoPows 2 := by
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
private theorem cert_0 : checkBlock 1001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_1 : checkBlock 2001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_2 : checkBlock 3001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_3 : checkBlock 4001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_4 : checkBlock 5001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_5 : checkBlock 6001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_6 : checkBlock 7001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_7 : checkBlock 8001 500 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem cert_8 : checkBlock 9001 500 = true := by decide +kernel

/-- The bounded odd range 1001 ≤ n ≤ 9999 admits the stronger bound of two powers of two. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1001 ≤ n → n ≤ 9999 → n ∈ Erdos10.sumPrimeAndTwoPows 2

/-- The remaining odd tail n ≥ 10001 with three powers of two. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 10001 ≤ n → n ∈ Erdos10.sumPrimeAndTwoPows 3

theorem bounded_odd : H1 := by
  intro n hodd hlo hhi
  rcases Nat.lt_or_ge n 2001 with h | h
  · exact checkBlock_sound 1001 500 ⟨500, rfl⟩ (by omega) cert_0 n hodd (by omega) h
  rcases Nat.lt_or_ge n 3001 with h | h
  · exact checkBlock_sound 2001 500 ⟨1000, rfl⟩ (by omega) cert_1 n hodd (by omega) h
  rcases Nat.lt_or_ge n 4001 with h | h
  · exact checkBlock_sound 3001 500 ⟨1500, rfl⟩ (by omega) cert_2 n hodd (by omega) h
  rcases Nat.lt_or_ge n 5001 with h | h
  · exact checkBlock_sound 4001 500 ⟨2000, rfl⟩ (by omega) cert_3 n hodd (by omega) h
  rcases Nat.lt_or_ge n 6001 with h | h
  · exact checkBlock_sound 5001 500 ⟨2500, rfl⟩ (by omega) cert_4 n hodd (by omega) h
  rcases Nat.lt_or_ge n 7001 with h | h
  · exact checkBlock_sound 6001 500 ⟨3000, rfl⟩ (by omega) cert_5 n hodd (by omega) h
  rcases Nat.lt_or_ge n 8001 with h | h
  · exact checkBlock_sound 7001 500 ⟨3500, rfl⟩ (by omega) cert_6 n hodd (by omega) h
  rcases Nat.lt_or_ge n 9001 with h | h
  · exact checkBlock_sound 8001 500 ⟨4000, rfl⟩ (by omega) cert_7 n hodd (by omega) h
  exact checkBlock_sound 9001 500 ⟨4500, rfl⟩ (by omega) cert_8 n hodd (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3.H2 := by
  intro hsmall hlarge n hodd hlo
  rcases le_or_gt n 9999 with hle | hgt
  · obtain ⟨p, es, hp, hes, heq⟩ := hsmall n hodd hlo hle
    exact ⟨p, es, hp, by omega, heq⟩
  · have hodd_eq := Nat.odd_iff.mp hodd
    exact hlarge n hodd (by omega)

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R3_H2_R1
