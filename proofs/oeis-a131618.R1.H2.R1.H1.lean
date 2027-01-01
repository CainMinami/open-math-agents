import OMAReductions.R_oeis_a131618_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Data.List.GetD

-- Agent: Muse
-- Model: Muse Spark

/-- Finite certificate: the digit at position 54 of `3 ^ 50001` is 4,
computed by a modular residue chain modulo `10 ^ 55` (repeated squaring
with explicit residues), then transferred to `Nat.digits` via
`Nat.getD_digits`. -/
theorem OMA.solution : OMA.R_oeis_a131618_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a131618_R1_H2_R1.H1
  intro k _ hk
  subst hk
  have hM : (0:ℕ) < 10^55 := by positivity
  have p0 : (3:ℕ)^(2^0) % 10^55 = 3 := by decide
  have p1 : (3:ℕ)^(2^1) % 10^55 = 9 := by
    have e : (2:ℕ)^1 = 2^0 + 2^0 := by decide
    rw [e, pow_add, Nat.mul_mod, p0]
    decide
  have p2 : (3:ℕ)^(2^2) % 10^55 = 81 := by
    have e : (2:ℕ)^2 = 2^1 + 2^1 := by decide
    rw [e, pow_add, Nat.mul_mod, p1]
    decide
  have p3 : (3:ℕ)^(2^3) % 10^55 = 6561 := by
    have e : (2:ℕ)^3 = 2^2 + 2^2 := by decide
    rw [e, pow_add, Nat.mul_mod, p2]
    decide
  have p4 : (3:ℕ)^(2^4) % 10^55 = 43046721 := by
    have e : (2:ℕ)^4 = 2^3 + 2^3 := by decide
    rw [e, pow_add, Nat.mul_mod, p3]
    decide
  have p5 : (3:ℕ)^(2^5) % 10^55 = 1853020188851841 := by
    have e : (2:ℕ)^5 = 2^4 + 2^4 := by decide
    rw [e, pow_add, Nat.mul_mod, p4]
    decide
  have p6 : (3:ℕ)^(2^6) % 10^55 = 3433683820292512484657849089281 := by
    have e : (2:ℕ)^6 = 2^5 + 2^5 := by decide
    rw [e, pow_add, Nat.mul_mod, p5]
    decide
  have p7 : (3:ℕ)^(2^7) % 10^55 = 4577738583171520872861412518665678211592275841109096961 := by
    have e : (2:ℕ)^7 = 2^6 + 2^6 := by decide
    rw [e, pow_add, Nat.mul_mod, p6]
    decide
  have p8 : (3:ℕ)^(2^8) % 10^55 = 6072629766435941001769154109609521811665540548899435521 := by
    have e : (2:ℕ)^8 = 2^7 + 2^7 := by decide
    rw [e, pow_add, Nat.mul_mod, p7]
    decide
  have p9 : (3:ℕ)^(2^9) % 10^55 = 2338121043399668242276591791504658985882995272436541441 := by
    have e : (2:ℕ)^9 = 2^8 + 2^8 := by decide
    rw [e, pow_add, Nat.mul_mod, p8]
    decide
  have p10 : (3:ℕ)^(2^10) % 10^55 = 3899256524297198527698749274196276811060702333710356481 := by
    have e : (2:ℕ)^10 = 2^9 + 2^9 := by decide
    rw [e, pow_add, Nat.mul_mod, p9]
    decide
  have p11 : (3:ℕ)^(2^11) % 10^55 = 6640151307376800250725427496845607662821346676098703361 := by
    have e : (2:ℕ)^11 = 2^10 + 2^10 := by decide
    rw [e, pow_add, Nat.mul_mod, p10]
    decide
  have p12 : (3:ℕ)^(2^12) % 10^55 = 8473062504803871685643230134991892294944498425472696321 := by
    have e : (2:ℕ)^12 = 2^11 + 2^11 := by decide
    rw [e, pow_add, Nat.mul_mod, p11]
    decide
  have p13 : (3:ℕ)^(2^13) % 10^55 = 2582147008440588562531352880124503234599030661886935041 := by
    have e : (2:ℕ)^13 = 2^12 + 2^12 := by decide
    rw [e, pow_add, Nat.mul_mod, p12]
    decide
  have p14 : (3:ℕ)^(2^14) % 10^55 = 7208882718832681686515541803785544677535237968953671681 := by
    have e : (2:ℕ)^14 = 2^13 + 2^13 := by decide
    rw [e, pow_add, Nat.mul_mod, p13]
    decide
  have p15 : (3:ℕ)^(2^15) % 10^55 = 8817156695951877179951737466640035684264658091141365761 := by
    have e : (2:ℕ)^15 = 2^14 + 2^14 := by decide
    rw [e, pow_add, Nat.mul_mod, p14]
    decide
  have hres : (3:ℕ)^50001 % 10^55 = 4256187617666961699290067577781855896251323298283000003 := by
    have q0 : (3:ℕ)^1 % 10^55 = 3 := by
      have e : (1:ℕ) = 2^0 := by decide
      rw [e]; exact p0
    have q1 : (3:ℕ)^17 % 10^55 = 129140163 := by
      have e : (17:ℕ) = 1 + 2^4 := by decide
      rw [e, pow_add, Nat.mul_mod, q0, p4]
      decide
    have q2 : (3:ℕ)^81 % 10^55 = 443426488243037769948249630619149892803 := by
      have e : (81:ℕ) = 17 + 2^6 := by decide
      rw [e, pow_add, Nat.mul_mod, q1, p6]
      decide
    have q3 : (3:ℕ)^337 % 10^55 = 3477246946112810148535313507889074737242512454360455363 := by
      have e : (337:ℕ) = 81 + 2^8 := by decide
      rw [e, pow_add, Nat.mul_mod, q2, p8]
      decide
    have q4 : (3:ℕ)^849 % 10^55 = 6403937952131811480055573729183327177583003653580198083 := by
      have e : (849:ℕ) = 337 + 2^9 := by decide
      rw [e, pow_add, Nat.mul_mod, q3, p9]
      decide
    have q5 : (3:ℕ)^17233 % 10^55 = 9147053974830456218286844659203663949321384518127587523 := by
      have e : (17233:ℕ) = 849 + 2^14 := by decide
      rw [e, pow_add, Nat.mul_mod, q4, p14]
      decide
    have q6 : (3:ℕ)^50001 % 10^55 = 4256187617666961699290067577781855896251323298283000003 := by
      have e : (50001:ℕ) = 17233 + 2^15 := by decide
      rw [e, pow_add, Nat.mul_mod, q5, p15]
      decide
    exact q6
  have hdigit : (3:ℕ)^50001 / 10^54 % 10 = 4 := by
    have hdecomp : (3:ℕ)^50001 = 4256187617666961699290067577781855896251323298283000003 + 10^54 * (10 * ((3:ℕ)^50001 / 10^55)) := by
      have h := Nat.div_add_mod ((3:ℕ)^50001) (10^55)
      rw [hres] at h
      have e : (10:ℕ)^55 = 10^54 * 10 := by rw [pow_succ]
      nth_rewrite 1 [← h]; rw [e]; ring
    rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity : (0:ℕ) < 10^54)]
    have hr : 4256187617666961699290067577781855896251323298283000003 / 10^54 % 10 = 4 := by decide
    omega
  have hget : (Nat.digits 10 ((3:ℕ)^50001)).getD 54 0 = 4 := by
    rw [Nat.getD_digits _ _ (by norm_num : 2 ≤ 10)]
    exact hdigit
  have hlen : 54 < (Nat.digits 10 ((3:ℕ)^50001)).length := by
    by_contra h
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)] at hget
    exact absurd hget (by decide)
  have hmem := List.getElem_mem (l := Nat.digits 10 ((3:ℕ)^50001)) (i := 54) hlen
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at hget
  -- hget : (digits ..)[54] = 4 after simp of Option.getD
