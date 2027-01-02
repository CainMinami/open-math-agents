import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Characterize the first prime divisor using the roots of five modulo odd primes. -/

open Filter Finset OeisA115366

private theorem odd_poly (k : ℕ) : ¬ 2 ∣ k^2 + 3*k + 1 := by
  rcases Nat.even_or_odd k with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [show (t+t)^2 + 3*(t+t) + 1 = 2*(2*t^2+3*t)+1 by ring]
    omega
  · rw [show (2*t+1)^2 + 3*(2*t+1) + 1 = 2*(2*t^2+5*t+2)+1 by ring]
    omega

private theorem hit_iff (k p : ℕ) (hp : Nat.Prime p) :
    p ∣ k^2 + 3*k + 1 ↔ p ≠ 2 ∧ (2*k+3)^2 % p = 5 % p := by
  rw [show (2*k+3)^2 = 5 + 4*(k^2+3*k+1) by ring]
  have ha : (5 + 4*(k^2+3*k+1)) % p = 5 % p ↔ p ∣ 4*(k^2+3*k+1) := by
    change 5 + 4*(k^2+3*k+1) ≡ 5 [MOD p] ↔ _
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left]
  rw [ha, hp.dvd_mul]
  constructor
  · intro h
    exact ⟨fun e => odd_poly k (e ▸ h), Or.inr h⟩
  · rintro ⟨hne,h|h⟩
    · have hd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
      exact (hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)).elim
    · exact h

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k p hk
  have hp := Nat.minFac_prime (by nlinarith : k^2 + 3*k + 1 ≠ 1)
  have hd := Nat.minFac_dvd (k^2 + 3*k + 1)
  constructor
  · rintro ⟨rfl, hle⟩
    obtain ⟨hne, he⟩ := (hit_iff k _ hp).mp hd
    refine ⟨hp, hle, hne, he, ?_⟩
    intro q hq hprim hne' heq
    exact (not_le_of_gt (mem_range.mp hq))
      (Nat.minFac_le_of_dvd hprim.two_le ((hit_iff k q hprim).mpr ⟨hne',heq⟩))
  · rintro ⟨hprim,hle,hne,he,hsmall⟩
    refine ⟨le_antisymm (Nat.minFac_le_of_dvd hprim.two_le
      ((hit_iff k p hprim).mpr ⟨hne,he⟩)) ?_, hle⟩
    by_contra! hlt
    exact hsmall _ (mem_range.mpr hlt) hp ((hit_iff k _ hp).mp hd).1 ((hit_iff k _ hp).mp hd).2
