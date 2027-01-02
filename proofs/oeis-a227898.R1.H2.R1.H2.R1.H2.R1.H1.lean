import OMAReductions.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n x hx hnx hs
  have lt (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : p < q)
      (h3 : n^2 < p^3) (h2 : q^2 ≤ x) (hd : p ∣ x) (he : q ∣ x) : False := by
    obtain ⟨t,ht⟩ := ((Nat.coprime_primes hp hq).mpr h.ne).mul_dvd_of_dvd_of_dvd hd he
    have h1 : 1 < t := by
      by_contra! h0
      have hle := Nat.mul_le_mul_left (p*q) h0
      have hlt := Nat.mul_lt_mul_of_pos_right h hq.pos
      rw [pow_two] at h2
      omega
    have ht' : t < p := by
      by_contra! h0
      have heq : p^3 ≤ x := by
        rw [ht,pow_succ,pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left p h.le) h0
      omega
    have ht3 : t^3 < n^2 := by
      apply lt_of_le_of_lt _ hnx
      rw [ht,pow_succ,pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ht'.le (ht'.trans h).le)
    have htn : t < n := by
      by_contra! h0
      have := (Nat.pow_le_pow_left h0 2).trans
        (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 3))
      omega
    have hl := Nat.minFac_le (by omega : 0 < t)
    apply hs t.minFac (Finset.mem_range.mpr (hl.trans_lt htn)) (Nat.minFac_prime h1.ne')
      ((Nat.pow_le_pow_left hl 3).trans ht3.le)
    rw [ht]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd t) _
  intro p q hp hq hp3 hq3 hp2 hq2 hd he
  rcases lt_trichotomy p q with h | h | h
  · exact (lt p q hp hq h hp3 hq2 hd he).elim
  · exact h
  · exact (lt q p hq hp h hq3 hp2 he hd).elim
