import OMAStatements.S_mo_255269_c2
import Mathlib

/-!
Let `L = 2^k` be the least power of two with `L ≥ s + 2`, `s = ⌊√x⌋`. Then `L ≤ 2s + 3` and
`L (L - 1) > x`, so the multiple `n = L q` of `L` in `[x, x + L)` has `q < L`; every odd prime factor of
`n` divides `q`, hence is `< L`, and its square is `< L q = n`.
-/

namespace SmoothGap

open OMA.S_mo_255269_c2

private lemma key {x L q : ℕ} (hx : 8 ≤ x) (hL : ∃ k, L = 2 ^ k) (hq : q < L) (hxn : x ≤ L * q) :
    Smooth (L * q) := by
  obtain ⟨k, rfl⟩ := hL
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  refine ⟨by omega, fun p hp => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
  · have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h)
    subst h2
    omega
  · have hpq : p ≤ q := Nat.le_of_dvd hq0 h
    have : p < 2 ^ k := lt_of_le_of_lt hpq hq
    calc p * p < 2 ^ k * p := Nat.mul_lt_mul_of_pos_right this hpp.pos
      _ ≤ 2 ^ k * q := Nat.mul_le_mul_left _ hpq

end SmoothGap

open OMA.S_mo_255269_c2 SmoothGap in
theorem OMA.solution : type_of% @OMA.S_mo_255269_c2.main := by
  intro x hx
  set s := Nat.sqrt x with hs
  have ex : ∃ k, s + 2 ≤ 2 ^ k := ⟨s + 2, (Nat.lt_two_pow_self).le⟩
  set k := Nat.find ex with hk
  have hk1 : s + 2 ≤ 2 ^ k := Nat.find_spec ex
  have hx1 : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
  have hk0 : k ≠ 0 := by
    intro h; rw [h] at hk1; simp at hk1
  have hk2 : 2 ^ k ≤ 2 * s + 3 := by
    have := Nat.find_min ex (show k - 1 < k by omega)
    have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  set L := 2 ^ k with hL
  have hLpos : 0 < L := by positivity
  set q := (x + L - 1) / L with hq
  have d1 := Nat.div_mul_le_self (x + L - 1) L
  have d2 := Nat.lt_div_mul_add (a := x + L - 1) hLpos
  rw [← hq] at d1 d2
  have hlow : x ≤ L * q := by rw [mul_comm]; omega
  have hhigh : L * q ≤ x + L - 1 := by rw [mul_comm]; omega
  have hqL : q < L := by
    by_contra h
    push Not at h
    have : L * L ≤ L * q := Nat.mul_le_mul_left L h
    have : (s + 2) * (s + 1) ≤ L * (L - 1) := Nat.mul_le_mul hk1 (by omega)
    have : L * (L - 1) + L = L * L := by
      cases L with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    have : L * q + 1 ≤ x + L := by omega
    have : (s + 1) * (s + 1) ≤ (s + 2) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  exact ⟨L * q, key hx ⟨k, rfl⟩ hqL hlow, hlow, by omega⟩
