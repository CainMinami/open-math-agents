import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H3.R2.H2.R1.H2.R1.H1.R1.H2
(the band `450 < u ≤ 600`): `u ^ 2 + d ^ p ≠ 2 ^ (p * t)`.

Write `X = p * a ^ 2` and `S = d + X = 2 ^ t`, so `2 ^ (p * t) = S ^ p`. The binomial
factorisation `S ^ p - d ^ p = (∑ i < p, S ^ i d ^ (p-1-i)) * X` has `p` terms each at least
`d ^ (p-1)`, and `X ≥ 1`; so `u ^ 2 = S ^ p - d ^ p ≥ p * (p * a ^ 2) * d ^ (p-1) ≥ 17 * 7 ^ 16`,
while `u ≤ 600` gives `u ^ 2 ≤ 600 ^ 2`. The arithmetic contradiction is `17 * 7 ^ 16 > 600 ^ 2`.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro u d p t a z hu1 hu2 hu3 hd8 hd7 hcop hp hp17 hp8 ht5 htodd ha hz haodd hzodd hac hzc
    heq hu hd3 hd5 hd11 hd13 hd19 hd29 hsq h24 h16 hsum
  have hSp : 2 ^ (p * t) = (d + p * a ^ 2) ^ p := by
    rw [mul_comm p t, pow_mul, ← heq]
  have hXd : d + p * a ^ 2 - d = p * a ^ 2 := by omega
  have hgeom := geom_sum₂_mul_of_le (x := d) (y := d + p * a ^ 2) (by omega : d ≤ d + p * a ^ 2) p
  rw [hXd] at hgeom
  have hsumge : p * d ^ (p - 1) ≤
      ∑ i ∈ Finset.range p, d ^ i * (d + p * a ^ 2) ^ (p - 1 - i) := by
    calc p * d ^ (p - 1) = ∑ i ∈ Finset.range p, d ^ (p - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range p, d ^ i * (d + p * a ^ 2) ^ (p - 1 - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ p - 1 := by
            have := Finset.mem_range.mp hi
            omega
          have h1 : d ^ (p - 1 - i) ≤ (d + p * a ^ 2) ^ (p - 1 - i) :=
            Nat.pow_le_pow_left (by omega) (p - 1 - i)
          calc d ^ (p - 1) = d ^ i * d ^ (p - 1 - i) := by
                rw [← pow_add]
                congr 1
                omega
            _ ≤ d ^ i * (d + p * a ^ 2) ^ (p - 1 - i) := Nat.mul_le_mul_left _ h1
  have hbig : p * (p * a ^ 2) * d ^ (p - 1) ≥ 17 * 7 ^ 16 := by
    have h1 : d ^ (p - 1) ≥ 7 ^ 16 := by
      refine le_trans ?_ (Nat.pow_le_pow_left (by omega : 7 ≤ d) (p - 1))
      exact Nat.pow_le_pow_right (by norm_num) (by omega : 16 ≤ p - 1)
    have ha1 : 1 ≤ a ^ 2 := by
      simpa using Nat.pow_le_pow_left ha 2
    have h3 : 1 ≤ p * a ^ 2 := le_trans (by norm_num) (Nat.mul_le_mul hp17 ha1)
    have h2 : p * (p * a ^ 2) ≥ 17 := by
      simpa using Nat.mul_le_mul hp17 h3
    calc p * (p * a ^ 2) * d ^ (p - 1) = (p * (p * a ^ 2)) * d ^ (p - 1) := by ring
      _ ≥ 17 * 7 ^ 16 := Nat.mul_le_mul h2 h1
  have hdiff : (d + p * a ^ 2) ^ p - d ^ p ≥ 17 * 7 ^ 16 := by
    rw [← hgeom]
    calc 17 * 7 ^ 16 ≤ p * (p * a ^ 2) * d ^ (p - 1) := hbig
      _ = p * d ^ (p - 1) * (p * a ^ 2) := by ring
      _ ≤ (∑ i ∈ Finset.range p, d ^ i * (d + p * a ^ 2) ^ (p - 1 - i)) * (p * a ^ 2) :=
          Nat.mul_le_mul_right _ hsumge
  have hu2eq : u ^ 2 = (d + p * a ^ 2) ^ p - d ^ p := by omega
  have hu2le : u ^ 2 ≤ 600 ^ 2 := Nat.pow_le_pow_left hu2 2
  omega
