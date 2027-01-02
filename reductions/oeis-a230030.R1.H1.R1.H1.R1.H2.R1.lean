import OMAReductions.R_oeis_a230030_R1_H1_R1_H1_R1
import Mathlib

/-!
# Quinary tails of 25k^2 + 2k

Source: https://oeis.org/A230030

The residue of 25k^2 + 2k modulo 5^60 depends only on r = k mod 5^60. If one of the lowest 60
base-5 digits of 25r^2 + 2r (mod 5^60) is at least 2, then 25k^2 + 2k has that digit, so the
hypothesis of the step fails. So only k in the residue classes modulo 5^60 whose 60-digit tail
uses the digits 0 and 1 remain open. Already the lowest digit is 2r mod 5, so at most two of the
five classes modulo 5 survive. The open part is split by the parity of k.
-/

namespace OMA.R_oeis_a230030_R1_H1_R1_H1_R1_H2_R1

/-- Even k whose quinary tail of 25r^2 + 2r, r = k mod 5^60, uses only the digits 0 and 1. -/
def H1 : Prop := ∀ k : ℕ, 10000 < k → k % 2 = 0 →
  (∀ i < 60, (25 * (k % 5 ^ 60) ^ 2 + 2 * (k % 5 ^ 60)) % 5 ^ 60 / 5 ^ i % 5 ≤ 1) →
  (∀ d ∈ Nat.digits 5 (25*k^2 + 2*k), d ≤ 1) →
  25*k+1 = 1 ∨ 25*k+1 = 6132750376 ∨ ∃ j : ℕ,
    25*k+1 = 25*(5^(j+4))^4+15*(5^(j+4))^3+3*5^(j+4)+1-4*(5^(j+4))^2

/-- Odd k whose quinary tail of 25r^2 + 2r, r = k mod 5^60, uses only the digits 0 and 1. -/
def H2 : Prop := ∀ k : ℕ, 10000 < k → k % 2 = 1 →
  (∀ i < 60, (25 * (k % 5 ^ 60) ^ 2 + 2 * (k % 5 ^ 60)) % 5 ^ 60 / 5 ^ i % 5 ≤ 1) →
  (∀ d ∈ Nat.digits 5 (25*k^2 + 2*k), d ≤ 1) →
  25*k+1 = 1 ∨ 25*k+1 = 6132750376 ∨ ∃ j : ℕ,
    25*k+1 = 25*(5^(j+4))^4+15*(5^(j+4))^3+3*5^(j+4)+1-4*(5^(j+4))^2

/-- A nonzero digit value at position i is a digit. -/
lemma digit {n i d : ℕ} (hd : n / 5 ^ i % 5 = d) (pos : 0 < d) : d ∈ Nat.digits 5 n := by
  have lo : 5 ^ i ≤ n := by
    by_contra! small
    rw [Nat.div_eq_of_lt small] at hd
    omega
  have h : i < (Nat.digits 5 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 5) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 5)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, hd] at e
  change (Nat.digits 5 n)[i] = d at e
  rw [← e]
  exact List.getElem_mem h

/-- A digit below position 60 only depends on the residue modulo 5^60. -/
lemma low {n i : ℕ} (hi : i < 60) : n % 5 ^ 60 / 5 ^ i % 5 = n / 5 ^ i % 5 := by
  have split : 5 ^ 60 = 5 ^ i * 5 ^ (60 - i) := by
    rw [← pow_add]
    congr 1
    omega
  rw [split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 5 (by omega)

lemma residue (k : ℕ) :
    (25 * (k % 5 ^ 60) ^ 2 + 2 * (k % 5 ^ 60)) % 5 ^ 60 = (25 * k ^ 2 + 2 * k) % 5 ^ 60 := by
  have h : k % 5 ^ 60 ≡ k [MOD 5 ^ 60] := Nat.mod_modEq k _
  exact ((h.pow 2).mul_left 25).add (h.mul_left 2)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hk hd
  by_cases hyp : ∀ i < 60, (25 * (k % 5 ^ 60) ^ 2 + 2 * (k % 5 ^ 60)) % 5 ^ 60 / 5 ^ i % 5 ≤ 1
  · rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact h1 k hk h hyp hd
    · exact h2 k hk h hyp hd
  · push Not at hyp
    obtain ⟨i, hi, big⟩ := hyp
    rw [residue, low hi] at big
    have mem := digit (n := 25 * k ^ 2 + 2 * k) (i := i)
      (d := (25 * k ^ 2 + 2 * k) / 5 ^ i % 5) rfl (by omega)
    have := hd _ mem
    omega

end OMA.R_oeis_a230030_R1_H1_R1_H1_R1_H2_R1
