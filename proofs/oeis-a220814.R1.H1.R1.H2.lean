import OMAReductions.R_oeis_a220814_R1_H1_R1
import Mathlib

private lemma middleFactors (m : ℕ) (hm : 1 < m) (hl : m^3 < m.minFac^8)
    (hu : m.minFac^9 ≤ m^4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = m ∧ q^3 < p^5 ∧ p^5 ≤ q^4 := by
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hl' : q^3 < p^5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^3))
    rw [← mul_pow, he, ← pow_add]
    exact hl
  have hu' : p^5 ≤ q^4 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp.pos 4)
    rw [← pow_add, ← mul_pow, he]
    exact hu
  have hpq : p ≤ q := by
    by_contra! h
    exact (not_le_of_gt ((Nat.pow_lt_pow_left h (by decide : (4:ℕ) ≠ 0)).trans_le
      (Nat.pow_le_pow_right hp.pos (by decide : (4:ℕ) ≤ 5)))) hu'
  refine ⟨p,q,hp,?_,he,hl',hu'⟩
  by_contra hc
  have hq : 1 < q := hp.one_lt.trans_le hpq
  have hd : q.minFac ∣ m := he ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) p
  have hmin : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd
  have hsq : p^2 ≤ q :=
    (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  apply hl'.not_ge
  calc
    _ ≤ p^6 := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hsq _

theorem OMA.solution : OMA.R_oeis_a220814_R1_H1_R1.H2 := middleFactors
