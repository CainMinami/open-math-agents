import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-! Reduce the cubic binomial congruence to a failure at one smaller cofactor.
The precision keeps all copies of the chosen prime in the modulus, even when
the cofactor itself is still divisible by that prime. -/

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2_H1_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ p n e : ℕ, p.Prime → 3 ≤ p → 0 < n →
    Nat.Coprime (p*n) 3 → p^e ∣ p*n → a (p*n) ≡ a n [MOD (p^e)^3]

def H2 : Prop :=
  ∀ h m : ℕ, 9 ≤ h → h.Prime → 152 < m → Odd m → 3*m = 2^h+1 →
    (∀ p e : ℕ, p.Prime → m ≠ p^e) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 8 = 1 ∨ p % 8 = 3) ∧ 2*h ∣ p-1) →
    (∀ p e t : ℕ, p.Prime → 0 < e → m = p^e*t → a (2*t) ≡ 1 [MOD p^2]) →
    (∀ p e t j : ℕ, p.Prime → 0 < e → ¬p ∣ t → 2*m = p^e*t → 0 < j →
      (t-1) % p^j + (3*t) % p^j < p^j) →
    ∃ p e t : ℕ, p.Prime ∧ 0 < e ∧ p^e ∣ m ∧ m = p*t ∧
      ¬ (a (2*t) ≡ 1 [MOD (p^e)^3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro hdesc hlocal h m hh hpr hm ho hs hpow hres hcof hcuts he
  obtain ⟨p, e, t, hp, _, hd, ht, hfail⟩ :=
    hlocal h m hh hpr hm ho hs hpow hres hcof hcuts
  have h3 : Nat.Coprime (2*m) 3 := by
    apply Nat.Coprime.symm
    have hp3 : Nat.Prime 3 := by decide
    apply hp3.coprime_iff_not_dvd.mpr
    intro hdiv
    rcases hp3.dvd_mul.mp hdiv with h2 | h3
    · exact (by decide : ¬ 3 ∣ 2) h2
    · have hle := Nat.le_of_dvd (by decide : 0 < 3-1) (hres 3 hp3 h3).2
      omega
  have hp3 : 3 ≤ p := by
    have hn : p ≠ 2 := by
      intro h2
      apply Nat.not_even_iff_odd.mpr ho
      exact even_iff_two_dvd.mpr (by rw [ht, h2]; exact dvd_mul_right _ _)
    have := hp.two_le
    omega
  have hpos : 0 < 2*t := by
    by_contra! hx
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have heq : 2*m = p*(2*t) := by rw [ht, mul_left_comm]
  have hd' : p^e ∣ 2*m := dvd_mul_of_dvd_right hd 2
  have hsmall := he.of_dvd (pow_dvd_pow_of_dvd hd' 3)
  rw [heq] at h3 hd' hsmall
  exact hfail ((hdesc p (2*t) e hp hp3 hpos h3 hd').symm.trans hsmall)

end OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2_H1_R1
