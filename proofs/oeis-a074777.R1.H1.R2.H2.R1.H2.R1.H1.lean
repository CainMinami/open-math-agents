import OMAReductions.R_oeis_a074777_R1_H1_R2_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Both primes are 1 modulo 2r. For r=5 the first two possibilities
-- are 11 and 31, since 21 is composite. For r≥7 the spacing suffices.
open Nat Finset

private theorem product_bound {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hprime : r.Prime) (hr : 5 ≤ r) (ha : 2*r ∣ p-1) (hb : 2*r ∣ q-1) :
    341 ≤ p*q := by
  have h₁ := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) ha
  have h₂ := Nat.le_of_dvd (by omega : 0 < (q-1)-(p-1)) (Nat.dvd_sub hb ha)
  by_cases he : r = 5
  · subst r
    have hn : q ≠ 21 := by rintro rfl; exact (by decide : ¬ Nat.Prime 21) hq
    change 10 ∣ q-1 at hb
    exact Nat.mul_le_mul (by omega : 11 ≤ p) (by omega : 31 ≤ q)
  have h6 : r ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hprime
  exact (by decide : 341 ≤ 15*29).trans (Nat.mul_le_mul (by omega) (by omega))

private theorem bound {n p q r : ℕ} (hn : 0 < n) (h2 : 2 ∣ n)
    (hp : p ∈ n.primeFactors.erase 2) (hq : q ∈ n.primeFactors.erase 2)
    (hne : p ≠ q) (hr : r.Prime) (h5 : 5 ≤ r)
    (ha : r ∣ p-1) (hb : r ∣ q-1) : 682 ≤ n := by
  obtain ⟨hp2, hp⟩ := mem_erase.mp hp
  obtain ⟨hq2, hq⟩ := mem_erase.mp hq
  obtain ⟨hp, hpn, _⟩ := mem_primeFactors.mp hp
  obtain ⟨hq, hqn, _⟩ := mem_primeFactors.mp hq
  have hcop := (coprime_primes prime_two hr).mpr (by omega)
  have hp' : 2*r ∣ p-1 := hcop.mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega) ha
  have hq' : 2*r ∣ q-1 := hcop.mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := hq.odd_of_ne_two hq2; omega) hb
  have hprod : 341 ≤ p*q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact product_bound hp hq h hr h5 hp' hq'
    · rw [mul_comm]; exact product_bound hq hp h hr h5 hq' hp'
  have hc : Nat.Coprime 2 (p*q) := coprime_mul_iff_right.mpr
    ⟨(coprime_primes prime_two hp).mpr hp2.symm, (coprime_primes prime_two hq).mpr hq2.symm⟩
  have hd := ((coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpn hqn
  exact (Nat.mul_le_mul_left 2 hprod).trans (Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd h2 hd))

theorem OMA.solution : OMA.R_oeis_a074777_R1_H1_R2_H2_R1_H2_R1.H1 := by
  rintro n hn hi he p hp q hq hdiff r hr h5 ⟨ha,hb⟩
  have h2 : 2 ∣ n := ⟨_, he.symm⟩
  have hne : p ≠ q := by rintro rfl; exact hdiff rfl
  have := bound (by omega : 0 < n) h2 hp hq hne hr h5
    (ha.trans (Nat.ordCompl_dvd _ _)) (hb.trans (Nat.ordCompl_dvd _ _))
  omega

