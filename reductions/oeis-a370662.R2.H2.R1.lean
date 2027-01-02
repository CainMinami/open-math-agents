import OMAReductions.R_oeis_a370662_R2

/-!
# A370662. Recover the exponent from the leading half in base three

Split the ternary expansion of 2^r - 1 into two nearly equal blocks.
If doubling has no carry, the leading block p has only digits zero and
one. Write L = p * 3^k for the truncated number. Then L < 2^r ≤ 2L,
so the exponent is forced by the leading block. The remaining test
is confined to the lower k positions of that one candidate.
-/

namespace OMA.R_oeis_a370662_R2_H2_R1

/-- Necessary conditions in terms of the leading block. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → (∀ j : ℕ, 2*((2^r-1)%3^j) < 3^j) →
    ∃ k p : ℕ, 1 ≤ k ∧ 3^(k-1) ≤ p ∧ p < 3^(k+1) ∧
      (∀ i : ℕ, p / 3^i % 3 ≤ 1) ∧
      r = Nat.log 2 (p*3^k) + 1 ∧ 2*(2^r-1 - p*3^k) < 3^k

/-- In each surviving leading block, find a carry within the lower block. -/
def H2 : Prop :=
  ∀ k p : ℕ, 1 ≤ k → 3^(k-1) ≤ p → p < 3^(k+1) →
    (∀ i : ℕ, p / 3^i % 3 ≤ 1) →
    let r := Nat.log 2 (p*3^k) + 1
    let s := (2^r-1)%3^k
    2*3^16 ≤ r → 2*(2^r-1 - p*3^k) < 3^k →
    (r % (2*3^53) < 9 ∨ 2*3^16 ≤ r % (2*3^53)) →
    (∀ j : ℕ, j ≤ 54 → 2*((2^r-1)%3^j) < 3^j) →
    ∃ j : ℕ, 54 < j ∧ j ≤ k ∧ 3^j ≤ 2*(s%3^j)

theorem main : H1 → H2 → OMA.R_oeis_a370662_R2.H2 := by
  intro lead tail r hr allowed clear
  by_contra no
  have small (j : ℕ) : 2*((2^r-1)%3^j) < 3^j := by
    rcases le_or_gt j 54 with lo | hi
    · exact clear j lo
    · exact lt_of_not_ge fun h => no ⟨j, hi, h⟩
  obtain ⟨k, p, hk, hl, hu, digits, e, gap⟩ := lead r (by omega) small
  have test := tail k p hk hl hu digits
  dsimp only at test
  rw [← e] at test
  obtain ⟨j, hj, le, bad⟩ := test hr gap allowed clear
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 le)] at bad
  exact no ⟨j, hj, bad⟩

end OMA.R_oeis_a370662_R2_H2_R1
