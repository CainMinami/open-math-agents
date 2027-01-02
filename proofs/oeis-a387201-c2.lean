import OMAStatements.S_oeis_a387201_c2
import Mathlib

/-!
Check the pair at four directly. Reduce the exponent modulo the periods
of three modulo five, seven and eleven, then exclude proper divisors.
-/

open OMA.S_oeis_a387201_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387201_c2.main := by
  refine ⟨by decide, ⟨Nat.prime_def.mp (by norm_num [center] : Nat.Prime (center 4 - 1)),
    Nat.prime_def.mp (by norm_num [center] : Nat.Prime (center 4 + 1))⟩, ?_⟩
  intro k hk
  have large : 32 ≤ center k := by
    unfold center
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have avoid (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ 11) :
      center k % d ≠ 1 ∧ center k % d ≠ d - 1 := by
    have hm := hk.1.2 d
    have hp := hk.2.2 d
    have he := Nat.mod_add_div (center k) d
    constructor
    · intro h
      have hh := hm ⟨center k / d, by omega⟩
      omega
    · intro h
      have hh := hp ⟨center k / d + 1, by rw [mul_add, mul_one]; omega⟩
      omega
  have period (d b : ℕ) (h : 3^b ≡ 1 [MOD d]) :
      center k % d = (32 * 3^(k % b)) % d := by
    have hp := (h.pow (k / b)).mul_left (32 * 3^(k % b))
    rw [one_pow, mul_one, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div] at hp
    exact hp
  refine ⟨?_, ?_, ?_⟩
  · have hh := avoid 5 (by decide) (by decide)
    rw [period 5 4 (by decide)] at hh
    by_contra hn
    have ho : k % 4 % 2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
    rcases (show k % 4 = 1 ∨ k % 4 = 3 by omega) with h | h <;> rw [h] at hh <;> revert hh <;> decide
  · have hh := avoid 7 (by decide) (by decide)
    rw [period 7 6 (by decide)] at hh
    intro hn
    have ho : k % 6 % 3 = 2 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    rcases (show k % 6 = 2 ∨ k % 6 = 5 by omega) with h | h <;> rw [h] at hh <;> revert hh <;> decide
  · have hh := avoid 11 (by decide) (by decide)
    rw [period 11 5 (by decide)] at hh
    intro hn
    rw [hn] at hh
    revert hh
    decide
