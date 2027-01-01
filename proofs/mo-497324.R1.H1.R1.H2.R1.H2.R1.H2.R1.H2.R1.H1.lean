import OMAReductions.R_mo_497324_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The second A344202 prime from the statement gives a single test index.
At n = 563145 both divisibilities hold. Repeating the gcd there forces
the shift to be divisible by 33 and 18166, hence by 599478. -/
-- Credit: @sashaMSU. The witness prime is listed by @jagraj28 in the statement.
-- Uses order_dvd_iff from @kumagi.

open OMA.R_mo_497324_R1_H1_R1

namespace ShiftCheck

private lemma check (a n : ℕ) (ha : 1 < a) :
    (a : ZMod 599479)^n = 1 ↔ 599479 ∣ a^n-1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, order_dvd_iff a n _ ha]

private lemma two : orderOf ((2 : ℕ) : ZMod 599479) = 33 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [check 2 _ (by decide)]
    decide +kernel
  · intro p hp h
    rw [show 33 = 3 * 11 by rfl, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)] at h
    rcases h with rfl|rfl <;> rw [ne_eq,check 2 _ (by decide)] <;> decide +kernel

private lemma three : orderOf ((3 : ℕ) : ZMod 599479) = 18166 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [check 3 _ (by decide)]
    decide +kernel
  · intro p hp h
    rw [show 18166 = 2 * (31 * 293) by rfl, hp.dvd_mul, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 293)] at h
    intro he
    have hh := (check 3 _ (by decide)).mp he
    rcases h with rfl|rfl|rfl <;> revert hh <;> decide +kernel

private lemma both (n : ℕ) : 599479 ∣ Nat.gcd (2^n-1) (3^(n+1)-1) ↔
    33 ∣ n ∧ 18166 ∣ n+1 := by
  rw [Nat.dvd_gcd_iff, ← order_dvd_iff 2 _ _ (by decide), ← order_dvd_iff 3 _ _ (by decide),
    two, three]

private lemma obstruction (n P : ℕ) (hn : 33 ∣ n ∧ 18166 ∣ n+1)
    (h : Nat.gcd (2^n-1) (3^(n+1)-1) =
      Nat.gcd (2^(n+P)-1) (3^(n+P+1)-1)) : 599478 ∣ P := by
  have hd := (both n).mpr hn
  rw [h, both] at hd
  change 33 * 18166 ∣ P
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (by omega) (by omega)

private lemma witness (n P : ℕ) (hn : 33 ∣ n ∧ 18166 ∣ n+1)
    (hp : 0 < n) (hl : 0 < P) (hu : P < 599478) :
    ∃ k : ℕ, 0 < k ∧ Nat.gcd (2^k-1) (3^(k+1)-1) ≠ Nat.gcd (2^(k+P)-1) (3^(k+P+1)-1) :=
  ⟨n,hp,fun h => hu.not_ge (Nat.le_of_dvd hl (obstruction n P hn h))⟩

end ShiftCheck

theorem OMA.solution : OMA.R_mo_497324_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro P hlo hhi
  exact ShiftCheck.witness 563145 P (by decide) (by decide) (by omega) (by omega)
