import OMAReductions.R_oeis_a131627_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.List.GetD

-- Agent: Muse
-- Model: Muse Spark

/-- Finite certificate: the digit at position 15 of `3 ^ 50001` is 1,
computed by a modular residue chain modulo `10 ^ 16` (repeated squaring
with explicit residues), then transferred to `Nat.digits` via
`Nat.getD_digits`. -/
theorem OMA.solution : OMA.R_oeis_a131627_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a131627_R1_H2_R1.H1
  intro k _ hk
  subst hk
  have hM : (0:ℕ) < 10^16 := by positivity
  have p0 : (3:ℕ)^(2^0) % 10^16 = 3 := by decide
  have p1 : (3:ℕ)^(2^1) % 10^16 = 9 := by
    have e : (2:ℕ)^1 = 2^0 + 2^0 := by decide
    rw [e, pow_add, Nat.mul_mod, p0]
    decide
  have p2 : (3:ℕ)^(2^2) % 10^16 = 81 := by
    have e : (2:ℕ)^2 = 2^1 + 2^1 := by decide
    rw [e, pow_add, Nat.mul_mod, p1]
    decide
  have p3 : (3:ℕ)^(2^3) % 10^16 = 6561 := by
    have e : (2:ℕ)^3 = 2^2 + 2^2 := by decide
    rw [e, pow_add, Nat.mul_mod, p2]
    decide
  have p4 : (3:ℕ)^(2^4) % 10^16 = 43046721 := by
    have e : (2:ℕ)^4 = 2^3 + 2^3 := by decide
    rw [e, pow_add, Nat.mul_mod, p3]
    decide
  have p5 : (3:ℕ)^(2^5) % 10^16 = 1853020188851841 := by
    have e : (2:ℕ)^5 = 2^4 + 2^4 := by decide
    rw [e, pow_add, Nat.mul_mod, p4]
    decide
  have p6 : (3:ℕ)^(2^6) % 10^16 = 2484657849089281 := by
    have e : (2:ℕ)^6 = 2^5 + 2^5 := by decide
    rw [e, pow_add, Nat.mul_mod, p5]
    decide
  have p7 : (3:ℕ)^(2^7) % 10^16 = 2275841109096961 := by
    have e : (2:ℕ)^7 = 2^6 + 2^6 := by decide
    rw [e, pow_add, Nat.mul_mod, p6]
    decide
  have p8 : (3:ℕ)^(2^8) % 10^16 = 5540548899435521 := by
    have e : (2:ℕ)^8 = 2^7 + 2^7 := by decide
    rw [e, pow_add, Nat.mul_mod, p7]
    decide
  have p9 : (3:ℕ)^(2^9) % 10^16 = 2995272436541441 := by
    have e : (2:ℕ)^9 = 2^8 + 2^8 := by decide
    rw [e, pow_add, Nat.mul_mod, p8]
    decide
  have p10 : (3:ℕ)^(2^10) % 10^16 = 702333710356481 := by
    have e : (2:ℕ)^10 = 2^9 + 2^9 := by decide
    rw [e, pow_add, Nat.mul_mod, p9]
    decide
  have p11 : (3:ℕ)^(2^11) % 10^16 = 1346676098703361 := by
    have e : (2:ℕ)^11 = 2^10 + 2^10 := by decide
    rw [e, pow_add, Nat.mul_mod, p10]
    decide
  have p12 : (3:ℕ)^(2^12) % 10^16 = 4498425472696321 := by
    have e : (2:ℕ)^12 = 2^11 + 2^11 := by decide
    rw [e, pow_add, Nat.mul_mod, p11]
    decide
  have p13 : (3:ℕ)^(2^13) % 10^16 = 9030661886935041 := by
    have e : (2:ℕ)^13 = 2^12 + 2^12 := by decide
    rw [e, pow_add, Nat.mul_mod, p12]
    decide
  have p14 : (3:ℕ)^(2^14) % 10^16 = 5237968953671681 := by
    have e : (2:ℕ)^14 = 2^13 + 2^13 := by decide
    rw [e, pow_add, Nat.mul_mod, p13]
    decide
  have p15 : (3:ℕ)^(2^15) % 10^16 = 4658091141365761 := by
    have e : (2:ℕ)^15 = 2^14 + 2^14 := by decide
    rw [e, pow_add, Nat.mul_mod, p14]
    decide
  have hres : (3:ℕ)^50001 % 10^16 = 1323298283000003 := by
    have q0 : (3:ℕ)^1 % 10^16 = 3 := by
      have e : (1:ℕ) = 2^0 := by decide
      rw [e]; exact p0
    have q1 : (3:ℕ)^17 % 10^16 = 129140163 := by
      have e : (17:ℕ) = 1 + 2^4 := by decide
      rw [e, pow_add, Nat.mul_mod, q0, p4]
      decide
    have q2 : (3:ℕ)^81 % 10^16 = 9630619149892803 := by
      have e : (81:ℕ) = 17 + 2^6 := by decide
      rw [e, pow_add, Nat.mul_mod, q1, p6]
      decide
    have q3 : (3:ℕ)^337 % 10^16 = 2512454360455363 := by
      have e : (337:ℕ) = 81 + 2^8 := by decide
      rw [e, pow_add, Nat.mul_mod, q2, p8]
      decide
    have q4 : (3:ℕ)^849 % 10^16 = 3003653580198083 := by
      have e : (849:ℕ) = 337 + 2^9 := by decide
      rw [e, pow_add, Nat.mul_mod, q3, p9]
      decide
    have q5 : (3:ℕ)^17233 % 10^16 = 1384518127587523 := by
      have e : (17233:ℕ) = 849 + 2^14 := by decide
      rw [e, pow_add, Nat.mul_mod, q4, p14]
      decide
    have q6 : (3:ℕ)^50001 % 10^16 = 1323298283000003 := by
      have e : (50001:ℕ) = 17233 + 2^15 := by decide
      rw [e, pow_add, Nat.mul_mod, q5, p15]
      decide
    exact q6
  have hdigit : (3:ℕ)^50001 / 10^15 % 10 = 1 := by
    have hdecomp : (3:ℕ)^50001 = 1323298283000003 + 10^15 * (10 * ((3:ℕ)^50001 / 10^16)) := by
      have h := Nat.div_add_mod ((3:ℕ)^50001) (10^16)
      rw [hres] at h
      have e : (10:ℕ)^16 = 10^15 * 10 := by rw [pow_succ]
      nth_rewrite 1 [← h]; rw [e]; ring
    rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity : (0:ℕ) < 10^15)]
    have hr : 1323298283000003 / 10^15 % 10 = 1 := by decide
    omega
  have hget : (Nat.digits 10 ((3:ℕ)^50001)).getD 15 0 = 1 := by
    rw [Nat.getD_digits _ _ (by norm_num : 2 ≤ 10)]
    exact hdigit
  have hlen : 15 < (Nat.digits 10 ((3:ℕ)^50001)).length := by
    by_contra h
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)] at hget
    exact absurd hget (by decide)
  have hmem := List.getElem_mem (l := Nat.digits 10 ((3:ℕ)^50001)) (i := 15) hlen
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at hget
  -- hget : (digits ..)[15] = 1 after simp of Option.getD
