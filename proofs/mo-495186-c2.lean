import OMAStatements.S_mo_495186_c2
import Mathlib

namespace P495186

open OMA.S_mo_495186_c2

lemma three_dvd (a b c : ℕ) (h : Good a b c) : 3 ∣ a := by
  obtain ⟨⟨-, -, -, -, -, -, he⟩, -⟩ := h
  have h9 : (3 : ℤ) ∣ 400 * (a : ℤ) ^ 4 := by
    rw [← he]; exact Dvd.dvd.mul_right (by norm_num) _
  have hp : Prime (3 : ℤ) := Int.prime_three
  rcases hp.dvd_or_dvd h9 with h | h
  · norm_num at h
  · have := hp.dvd_of_dvd_pow h
    exact_mod_cast this

lemma scale (a b c k : ℕ) (hk : 0 < k) (h : Good a b c) : Good (k * a) (k * b) (k * c) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, he⟩, ho⟩ := h
  refine ⟨⟨Nat.mul_pos hk h1, Nat.mul_pos hk h2, Nat.mul_pos hk h3, ?_, ?_, ?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · push_cast
    have : 9 * (4 * ((k : ℤ) * a) ^ 2 * ((k : ℤ) * b) ^ 2 - (((k : ℤ) * c) ^ 2 - ((k : ℤ) * a) ^ 2 - ((k : ℤ) * b) ^ 2) ^ 2)
        = (k : ℤ) ^ 4 * (9 * (4 * (a : ℤ) ^ 2 * b ^ 2 - ((c : ℤ) ^ 2 - a ^ 2 - b ^ 2) ^ 2)) := by ring
    rw [this, he]; ring
  · have : 0 < k ^ 2 := by positivity
    calc (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) := by ring
      _ < k ^ 2 * c ^ 2 := Nat.mul_lt_mul_of_pos_left ho this
      _ = (k * c) ^ 2 := by ring

end P495186

theorem OMA.solution : type_of% @OMA.S_mo_495186_c2.main := by
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    P495186.three_dvd, P495186.scale⟩ <;>
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
