import OMAReductions.R_oeis_a097588_R1_H2_R1_H3_R2
import Mathlib

open Finset

private theorem leastD (p q : ℕ) (hlo : 1000 < p) (hhi : p ≤ 10000)
    (hq : q.Prime) (hpq : p < q) (hw : q < 8*p)
    (hc : (primorial p-q).Coprime (primorial 35001))
    (hn : ¬ (primorial p-q).Prime) :
    let M := primorial p
    let r := (M-q).minFac
    q ≤ M ∧ Odd (M-q) ∧ r.Prime ∧ 35001 < r ∧ r^2 ≤ M-q ∧ q-p < 2*r := by
  have hl : 510510 ≤ primorial p := by
    have h17 : primorial 17 = 510510 := by decide +kernel
    rw [← h17]
    exact primorial_mono (by omega)
  have hp' : 1 < primorial p - q := by omega
  have h2 : 2 ∣ primorial p := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have ho : Odd (primorial p - q) := Nat.odd_iff.mpr (by have := hq.eq_two_or_odd; omega)
  let r := (primorial p - q).minFac
  have hr : r.Prime := Nat.minFac_prime hp'.ne'
  have hrd : r ∣ primorial p - q := Nat.minFac_dvd _
  have hgt : 35001 < r := by
    by_contra! h
    exact hr.ne_one ((Nat.Coprime.of_dvd_left hrd hc).eq_one_of_dvd
      (hr.dvd_primorial_iff.mpr h))
  have hsq : r^2 ≤ primorial p - q := Nat.minFac_sq_le_self (by omega) hn
  have hg : q-p < 2*r := by omega
  exact ⟨by omega,ho,hr,hgt,hsq,hg⟩

theorem OMA.solution : OMA.R_oeis_a097588_R1_H2_R1_H3_R2.H3 := leastD
