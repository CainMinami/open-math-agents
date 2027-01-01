import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Each even n with 614 < n <= 1228 outside the exception list is written as
n = (v - phi v) + 1 + m(m+1) with v odd, v < n and n - v prime, by a finite list
of witnesses checked case by case.  Primality of n - v (at most 1228) is checked
through gcd (n - v) (37!) = 1; the totients v - phi v are evaluated from the
factorisation of v.
-/

namespace Aux

/-- 37! as a literal. -/
def L37 : ℕ := 13763753091226345046315979581580902400000000

lemma L37_eq : L37 = Nat.factorial 37 := by decide +kernel

/-- If m <= 1369 and m is coprime to every prime up to 37, then m is prime. -/
lemma prime_of_gcd {m : ℕ} (h2 : 2 ≤ m) (hle : m ≤ 1369)
    (h : Nat.gcd m L37 = 1) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun q hq2 hqle hqdvd => ?_⟩
  have hqq : q * q ≤ m := Nat.le_sqrt.mp hqle
  have hq37 : q ≤ 37 := by
    by_contra hc
    have h1 : 38 ≤ q := by omega
    have h2 : 38 * 38 ≤ q * q := Nat.mul_le_mul h1 h1
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hp37 : p ≤ 37 := le_trans (Nat.le_of_dvd (by omega) hpdvd) hq37
  have hpm : p ∣ m := dvd_trans hpdvd hqdvd
  have hpL : p ∣ L37 := by
    rw [L37_eq]
    exact Nat.dvd_factorial hp.pos hp37
  have hgcd : p ∣ Nat.gcd m L37 := Nat.dvd_gcd hpm hpL
  rw [h] at hgcd
  exact hp.ne_one (Nat.dvd_one.mp hgcd)

lemma t_3 : (3 : ℕ) - (3 : ℕ).totient = 1 := by
  have h : (3 : ℕ).totient = 2 := by
    rw [show (3 : ℕ) = 3 by norm_num,
      Nat.totient_prime (by norm_num : Nat.Prime 3)] <;> norm_num
  rw [h] <;> norm_num

lemma t_7 : (7 : ℕ) - (7 : ℕ).totient = 1 := by
  have h : (7 : ℕ).totient = 6 := by
    rw [show (7 : ℕ) = 7 by norm_num,
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_21 : (21 : ℕ) - (21 : ℕ).totient = 9 := by
  have h : (21 : ℕ).totient = 12 := by
    rw [show (21 : ℕ) = 3 * (7) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (7)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_33 : (33 : ℕ) - (33 : ℕ).totient = 13 := by
  have h : (33 : ℕ).totient = 20 := by
    rw [show (33 : ℕ) = 3 * (11) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (11)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 11)] <;> norm_num
  rw [h] <;> norm_num

lemma t_45 : (45 : ℕ) - (45 : ℕ).totient = 21 := by
  have h : (45 : ℕ).totient = 24 := by
    rw [show (45 : ℕ) = 3^2 * (5) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (5)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 5)] <;> norm_num
  rw [h] <;> norm_num

lemma t_51 : (51 : ℕ) - (51 : ℕ).totient = 19 := by
  have h : (51 : ℕ).totient = 32 := by
    rw [show (51 : ℕ) = 3 * (17) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (17)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 17)] <;> norm_num
  rw [h] <;> norm_num

lemma t_69 : (69 : ℕ) - (69 : ℕ).totient = 25 := by
  have h : (69 : ℕ).totient = 44 := by
    rw [show (69 : ℕ) = 3 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_75 : (75 : ℕ) - (75 : ℕ).totient = 35 := by
  have h : (75 : ℕ).totient = 40 := by
    rw [show (75 : ℕ) = 3 * (5^2) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (5^2)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_81 : (81 : ℕ) - (81 : ℕ).totient = 27 := by
  have h : (81 : ℕ).totient = 54 := by
    rw [show (81 : ℕ) = 3^4 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 4)] <;> norm_num
  rw [h] <;> norm_num

lemma t_91 : (91 : ℕ) - (91 : ℕ).totient = 19 := by
  have h : (91 : ℕ).totient = 72 := by
    rw [show (91 : ℕ) = 7 * (13) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (13)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 13)] <;> norm_num
  rw [h] <;> norm_num

lemma t_93 : (93 : ℕ) - (93 : ℕ).totient = 33 := by
  have h : (93 : ℕ).totient = 60 := by
    rw [show (93 : ℕ) = 3 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_99 : (99 : ℕ) - (99 : ℕ).totient = 39 := by
  have h : (99 : ℕ).totient = 60 := by
    rw [show (99 : ℕ) = 3^2 * (11) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (11)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 11)] <;> norm_num
  rw [h] <;> norm_num

lemma t_115 : (115 : ℕ) - (115 : ℕ).totient = 27 := by
  have h : (115 : ℕ).totient = 88 := by
    rw [show (115 : ℕ) = 5 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_117 : (117 : ℕ) - (117 : ℕ).totient = 45 := by
  have h : (117 : ℕ).totient = 72 := by
    rw [show (117 : ℕ) = 3^2 * (13) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (13)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 13)] <;> norm_num
  rw [h] <;> norm_num

lemma t_121 : (121 : ℕ) - (121 : ℕ).totient = 11 := by
  have h : (121 : ℕ).totient = 110 := by
    rw [show (121 : ℕ) = 11^2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_123 : (123 : ℕ) - (123 : ℕ).totient = 43 := by
  have h : (123 : ℕ).totient = 80 := by
    rw [show (123 : ℕ) = 3 * (41) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (41)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 41)] <;> norm_num
  rw [h] <;> norm_num

lemma t_125 : (125 : ℕ) - (125 : ℕ).totient = 25 := by
  have h : (125 : ℕ).totient = 100 := by
    rw [show (125 : ℕ) = 5^3 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 3)] <;> norm_num
  rw [h] <;> norm_num

lemma t_143 : (143 : ℕ) - (143 : ℕ).totient = 23 := by
  have h : (143 : ℕ).totient = 120 := by
    rw [show (143 : ℕ) = 11 * (13) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (13)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 13)] <;> norm_num
  rw [h] <;> norm_num

lemma t_147 : (147 : ℕ) - (147 : ℕ).totient = 63 := by
  have h : (147 : ℕ).totient = 84 := by
    rw [show (147 : ℕ) = 3 * (7^2) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (7^2)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_155 : (155 : ℕ) - (155 : ℕ).totient = 35 := by
  have h : (155 : ℕ).totient = 120 := by
    rw [show (155 : ℕ) = 5 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_159 : (159 : ℕ) - (159 : ℕ).totient = 55 := by
  have h : (159 : ℕ).totient = 104 := by
    rw [show (159 : ℕ) = 3 * (53) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (53)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 53)] <;> norm_num
  rw [h] <;> norm_num

lemma t_169 : (169 : ℕ) - (169 : ℕ).totient = 13 := by
  have h : (169 : ℕ).totient = 156 := by
    rw [show (169 : ℕ) = 13^2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_175 : (175 : ℕ) - (175 : ℕ).totient = 55 := by
  have h : (175 : ℕ).totient = 120 := by
    rw [show (175 : ℕ) = 5^2 * (7) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5^2) (7)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_177 : (177 : ℕ) - (177 : ℕ).totient = 61 := by
  have h : (177 : ℕ).totient = 116 := by
    rw [show (177 : ℕ) = 3 * (59) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (59)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 59)] <;> norm_num
  rw [h] <;> norm_num

lemma t_183 : (183 : ℕ) - (183 : ℕ).totient = 63 := by
  have h : (183 : ℕ).totient = 120 := by
    rw [show (183 : ℕ) = 3 * (61) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (61)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 61)] <;> norm_num
  rw [h] <;> norm_num

lemma t_205 : (205 : ℕ) - (205 : ℕ).totient = 45 := by
  have h : (205 : ℕ).totient = 160 := by
    rw [show (205 : ℕ) = 5 * (41) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (41)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 41)] <;> norm_num
  rw [h] <;> norm_num

lemma t_209 : (209 : ℕ) - (209 : ℕ).totient = 29 := by
  have h : (209 : ℕ).totient = 180 := by
    rw [show (209 : ℕ) = 11 * (19) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (19)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 19)] <;> norm_num
  rw [h] <;> norm_num

lemma t_213 : (213 : ℕ) - (213 : ℕ).totient = 73 := by
  have h : (213 : ℕ).totient = 140 := by
    rw [show (213 : ℕ) = 3 * (71) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (71)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 71)] <;> norm_num
  rw [h] <;> norm_num

lemma t_217 : (217 : ℕ) - (217 : ℕ).totient = 37 := by
  have h : (217 : ℕ).totient = 180 := by
    rw [show (217 : ℕ) = 7 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_235 : (235 : ℕ) - (235 : ℕ).totient = 51 := by
  have h : (235 : ℕ).totient = 184 := by
    rw [show (235 : ℕ) = 5 * (47) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (47)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 47)] <;> norm_num
  rw [h] <;> norm_num

lemma t_253 : (253 : ℕ) - (253 : ℕ).totient = 33 := by
  have h : (253 : ℕ).totient = 220 := by
    rw [show (253 : ℕ) = 11 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_267 : (267 : ℕ) - (267 : ℕ).totient = 91 := by
  have h : (267 : ℕ).totient = 176 := by
    rw [show (267 : ℕ) = 3 * (89) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (89)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 89)] <;> norm_num
  rw [h] <;> norm_num

lemma t_279 : (279 : ℕ) - (279 : ℕ).totient = 99 := by
  have h : (279 : ℕ).totient = 180 := by
    rw [show (279 : ℕ) = 3^2 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (31)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_285 : (285 : ℕ) - (285 : ℕ).totient = 141 := by
  have h : (285 : ℕ).totient = 144 := by
    rw [show (285 : ℕ) = 3 * (5 * (19)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (5 * (19))),
      Nat.totient_mul (by decide : Nat.Coprime (5) (19)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 19)] <;> norm_num
  rw [h] <;> norm_num

lemma t_289 : (289 : ℕ) - (289 : ℕ).totient = 17 := by
  have h : (289 : ℕ).totient = 272 := by
    rw [show (289 : ℕ) = 17^2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 17) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_299 : (299 : ℕ) - (299 : ℕ).totient = 35 := by
  have h : (299 : ℕ).totient = 264 := by
    rw [show (299 : ℕ) = 13 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (13) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_303 : (303 : ℕ) - (303 : ℕ).totient = 103 := by
  have h : (303 : ℕ).totient = 200 := by
    rw [show (303 : ℕ) = 3 * (101) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (101)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 101)] <;> norm_num
  rw [h] <;> norm_num

lemma t_305 : (305 : ℕ) - (305 : ℕ).totient = 65 := by
  have h : (305 : ℕ).totient = 240 := by
    rw [show (305 : ℕ) = 5 * (61) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (61)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 61)] <;> norm_num
  rw [h] <;> norm_num

lemma t_309 : (309 : ℕ) - (309 : ℕ).totient = 105 := by
  have h : (309 : ℕ).totient = 204 := by
    rw [show (309 : ℕ) = 3 * (103) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (103)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 103)] <;> norm_num
  rw [h] <;> norm_num

lemma t_315 : (315 : ℕ) - (315 : ℕ).totient = 171 := by
  have h : (315 : ℕ).totient = 144 := by
    rw [show (315 : ℕ) = 3^2 * (5 * (7)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (5 * (7))),
      Nat.totient_mul (by decide : Nat.Coprime (5) (7)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_321 : (321 : ℕ) - (321 : ℕ).totient = 109 := by
  have h : (321 : ℕ).totient = 212 := by
    rw [show (321 : ℕ) = 3 * (107) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (107)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 107)] <;> norm_num
  rw [h] <;> norm_num

lemma t_341 : (341 : ℕ) - (341 : ℕ).totient = 41 := by
  have h : (341 : ℕ).totient = 300 := by
    rw [show (341 : ℕ) = 11 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_343 : (343 : ℕ) - (343 : ℕ).totient = 49 := by
  have h : (343 : ℕ).totient = 294 := by
    rw [show (343 : ℕ) = 7^3 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num : 0 < 3)] <;> norm_num
  rw [h] <;> norm_num

lemma t_369 : (369 : ℕ) - (369 : ℕ).totient = 129 := by
  have h : (369 : ℕ).totient = 240 := by
    rw [show (369 : ℕ) = 3^2 * (41) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (41)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 41)] <;> norm_num
  rw [h] <;> norm_num

lemma t_375 : (375 : ℕ) - (375 : ℕ).totient = 175 := by
  have h : (375 : ℕ).totient = 200 := by
    rw [show (375 : ℕ) = 3 * (5^3) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (5^3)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 3)] <;> norm_num
  rw [h] <;> norm_num

lemma t_377 : (377 : ℕ) - (377 : ℕ).totient = 41 := by
  have h : (377 : ℕ).totient = 336 := by
    rw [show (377 : ℕ) = 13 * (29) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (13) (29)),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 29)] <;> norm_num
  rw [h] <;> norm_num

lemma t_385 : (385 : ℕ) - (385 : ℕ).totient = 145 := by
  have h : (385 : ℕ).totient = 240 := by
    rw [show (385 : ℕ) = 5 * (7 * (11)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (7 * (11))),
      Nat.totient_mul (by decide : Nat.Coprime (7) (11)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 11)] <;> norm_num
  rw [h] <;> norm_num

lemma t_391 : (391 : ℕ) - (391 : ℕ).totient = 39 := by
  have h : (391 : ℕ).totient = 352 := by
    rw [show (391 : ℕ) = 17 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (17) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_393 : (393 : ℕ) - (393 : ℕ).totient = 133 := by
  have h : (393 : ℕ).totient = 260 := by
    rw [show (393 : ℕ) = 3 * (131) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (131)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 131)] <;> norm_num
  rw [h] <;> norm_num

lemma t_403 : (403 : ℕ) - (403 : ℕ).totient = 43 := by
  have h : (403 : ℕ).totient = 360 := by
    rw [show (403 : ℕ) = 13 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (13) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 13),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_411 : (411 : ℕ) - (411 : ℕ).totient = 139 := by
  have h : (411 : ℕ).totient = 272 := by
    rw [show (411 : ℕ) = 3 * (137) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (137)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 137)] <;> norm_num
  rw [h] <;> norm_num

lemma t_413 : (413 : ℕ) - (413 : ℕ).totient = 65 := by
  have h : (413 : ℕ).totient = 348 := by
    rw [show (413 : ℕ) = 7 * (59) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (59)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 59)] <;> norm_num
  rw [h] <;> norm_num

lemma t_427 : (427 : ℕ) - (427 : ℕ).totient = 67 := by
  have h : (427 : ℕ).totient = 360 := by
    rw [show (427 : ℕ) = 7 * (61) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (61)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 61)] <;> norm_num
  rw [h] <;> norm_num

lemma t_435 : (435 : ℕ) - (435 : ℕ).totient = 211 := by
  have h : (435 : ℕ).totient = 224 := by
    rw [show (435 : ℕ) = 3 * (5 * (29)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (5 * (29))),
      Nat.totient_mul (by decide : Nat.Coprime (5) (29)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 29)] <;> norm_num
  rw [h] <;> norm_num

lemma t_453 : (453 : ℕ) - (453 : ℕ).totient = 153 := by
  have h : (453 : ℕ).totient = 300 := by
    rw [show (453 : ℕ) = 3 * (151) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (151)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 151)] <;> norm_num
  rw [h] <;> norm_num

lemma t_473 : (473 : ℕ) - (473 : ℕ).totient = 53 := by
  have h : (473 : ℕ).totient = 420 := by
    rw [show (473 : ℕ) = 11 * (43) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (43)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 43)] <;> norm_num
  rw [h] <;> norm_num

lemma t_511 : (511 : ℕ) - (511 : ℕ).totient = 79 := by
  have h : (511 : ℕ).totient = 432 := by
    rw [show (511 : ℕ) = 7 * (73) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (73)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 73)] <;> norm_num
  rw [h] <;> norm_num

lemma t_515 : (515 : ℕ) - (515 : ℕ).totient = 107 := by
  have h : (515 : ℕ).totient = 408 := by
    rw [show (515 : ℕ) = 5 * (103) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (103)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 103)] <;> norm_num
  rw [h] <;> norm_num

lemma t_527 : (527 : ℕ) - (527 : ℕ).totient = 47 := by
  have h : (527 : ℕ).totient = 480 := by
    rw [show (527 : ℕ) = 17 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (17) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_535 : (535 : ℕ) - (535 : ℕ).totient = 111 := by
  have h : (535 : ℕ).totient = 424 := by
    rw [show (535 : ℕ) = 5 * (107) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (107)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 107)] <;> norm_num
  rw [h] <;> norm_num

lemma t_537 : (537 : ℕ) - (537 : ℕ).totient = 181 := by
  have h : (537 : ℕ).totient = 356 := by
    rw [show (537 : ℕ) = 3 * (179) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (179)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 179)] <;> norm_num
  rw [h] <;> norm_num

lemma t_539 : (539 : ℕ) - (539 : ℕ).totient = 119 := by
  have h : (539 : ℕ).totient = 420 := by
    rw [show (539 : ℕ) = 7^2 * (11) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7^2) (11)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 11)] <;> norm_num
  rw [h] <;> norm_num

lemma t_543 : (543 : ℕ) - (543 : ℕ).totient = 183 := by
  have h : (543 : ℕ).totient = 360 := by
    rw [show (543 : ℕ) = 3 * (181) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (181)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 181)] <;> norm_num
  rw [h] <;> norm_num

lemma t_551 : (551 : ℕ) - (551 : ℕ).totient = 47 := by
  have h : (551 : ℕ).totient = 504 := by
    rw [show (551 : ℕ) = 19 * (29) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (19) (29)),
      Nat.totient_prime (by norm_num : Nat.Prime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 29)] <;> norm_num
  rw [h] <;> norm_num

lemma t_565 : (565 : ℕ) - (565 : ℕ).totient = 117 := by
  have h : (565 : ℕ).totient = 448 := by
    rw [show (565 : ℕ) = 5 * (113) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (113)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 113)] <;> norm_num
  rw [h] <;> norm_num

lemma t_567 : (567 : ℕ) - (567 : ℕ).totient = 243 := by
  have h : (567 : ℕ).totient = 324 := by
    rw [show (567 : ℕ) = 3^4 * (7) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^4) (7)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 4),
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_573 : (573 : ℕ) - (573 : ℕ).totient = 193 := by
  have h : (573 : ℕ).totient = 380 := by
    rw [show (573 : ℕ) = 3 * (191) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (191)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 191)] <;> norm_num
  rw [h] <;> norm_num

lemma t_575 : (575 : ℕ) - (575 : ℕ).totient = 135 := by
  have h : (575 : ℕ).totient = 440 := by
    rw [show (575 : ℕ) = 5^2 * (23) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5^2) (23)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_581 : (581 : ℕ) - (581 : ℕ).totient = 89 := by
  have h : (581 : ℕ).totient = 492 := by
    rw [show (581 : ℕ) = 7 * (83) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (7) (83)),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 83)] <;> norm_num
  rw [h] <;> norm_num

lemma t_591 : (591 : ℕ) - (591 : ℕ).totient = 199 := by
  have h : (591 : ℕ).totient = 392 := by
    rw [show (591 : ℕ) = 3 * (197) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (197)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 197)] <;> norm_num
  rw [h] <;> norm_num

lemma t_597 : (597 : ℕ) - (597 : ℕ).totient = 201 := by
  have h : (597 : ℕ).totient = 396 := by
    rw [show (597 : ℕ) = 3 * (199) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (199)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 199)] <;> norm_num
  rw [h] <;> norm_num

lemma t_605 : (605 : ℕ) - (605 : ℕ).totient = 165 := by
  have h : (605 : ℕ).totient = 440 := by
    rw [show (605 : ℕ) = 5 * (11^2) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (11^2)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_625 : (625 : ℕ) - (625 : ℕ).totient = 125 := by
  have h : (625 : ℕ).totient = 500 := by
    rw [show (625 : ℕ) = 5^4 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 4)] <;> norm_num
  rw [h] <;> norm_num

lemma t_627 : (627 : ℕ) - (627 : ℕ).totient = 267 := by
  have h : (627 : ℕ).totient = 360 := by
    rw [show (627 : ℕ) = 3 * (11 * (19)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (11 * (19))),
      Nat.totient_mul (by decide : Nat.Coprime (11) (19)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 19)] <;> norm_num
  rw [h] <;> norm_num

lemma t_669 : (669 : ℕ) - (669 : ℕ).totient = 225 := by
  have h : (669 : ℕ).totient = 444 := by
    rw [show (669 : ℕ) = 3 * (223) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (223)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 223)] <;> norm_num
  rw [h] <;> norm_num

lemma t_671 : (671 : ℕ) - (671 : ℕ).totient = 71 := by
  have h : (671 : ℕ).totient = 600 := by
    rw [show (671 : ℕ) = 11 * (61) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (61)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 61)] <;> norm_num
  rw [h] <;> norm_num

lemma t_697 : (697 : ℕ) - (697 : ℕ).totient = 57 := by
  have h : (697 : ℕ).totient = 640 := by
    rw [show (697 : ℕ) = 17 * (41) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (17) (41)),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 41)] <;> norm_num
  rw [h] <;> norm_num

lemma t_699 : (699 : ℕ) - (699 : ℕ).totient = 235 := by
  have h : (699 : ℕ).totient = 464 := by
    rw [show (699 : ℕ) = 3 * (233) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (233)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 233)] <;> norm_num
  rw [h] <;> norm_num

lemma t_713 : (713 : ℕ) - (713 : ℕ).totient = 53 := by
  have h : (713 : ℕ).totient = 660 := by
    rw [show (713 : ℕ) = 23 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (23) (31)),
      Nat.totient_prime (by norm_num : Nat.Prime 23),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_735 : (735 : ℕ) - (735 : ℕ).totient = 399 := by
  have h : (735 : ℕ).totient = 336 := by
    rw [show (735 : ℕ) = 3 * (5 * (7^2)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (5 * (7^2))),
      Nat.totient_mul (by decide : Nat.Coprime (5) (7^2)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_737 : (737 : ℕ) - (737 : ℕ).totient = 77 := by
  have h : (737 : ℕ).totient = 660 := by
    rw [show (737 : ℕ) = 11 * (67) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (67)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 67)] <;> norm_num
  rw [h] <;> norm_num

lemma t_753 : (753 : ℕ) - (753 : ℕ).totient = 253 := by
  have h : (753 : ℕ).totient = 500 := by
    rw [show (753 : ℕ) = 3 * (251) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (251)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 251)] <;> norm_num
  rw [h] <;> norm_num

lemma t_759 : (759 : ℕ) - (759 : ℕ).totient = 319 := by
  have h : (759 : ℕ).totient = 440 := by
    rw [show (759 : ℕ) = 3 * (11 * (23)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (11 * (23))),
      Nat.totient_mul (by decide : Nat.Coprime (11) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_765 : (765 : ℕ) - (765 : ℕ).totient = 381 := by
  have h : (765 : ℕ).totient = 384 := by
    rw [show (765 : ℕ) = 3^2 * (5 * (17)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (5 * (17))),
      Nat.totient_mul (by decide : Nat.Coprime (5) (17)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 17)] <;> norm_num
  rw [h] <;> norm_num

lemma t_771 : (771 : ℕ) - (771 : ℕ).totient = 259 := by
  have h : (771 : ℕ).totient = 512 := by
    rw [show (771 : ℕ) = 3 * (257) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (257)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 257)] <;> norm_num
  rw [h] <;> norm_num

lemma t_775 : (775 : ℕ) - (775 : ℕ).totient = 175 := by
  have h : (775 : ℕ).totient = 600 := by
    rw [show (775 : ℕ) = 5^2 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5^2) (31)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_779 : (779 : ℕ) - (779 : ℕ).totient = 59 := by
  have h : (779 : ℕ).totient = 720 := by
    rw [show (779 : ℕ) = 19 * (41) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (19) (41)),
      Nat.totient_prime (by norm_num : Nat.Prime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 41)] <;> norm_num
  rw [h] <;> norm_num

lemma t_781 : (781 : ℕ) - (781 : ℕ).totient = 81 := by
  have h : (781 : ℕ).totient = 700 := by
    rw [show (781 : ℕ) = 11 * (71) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (71)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 71)] <;> norm_num
  rw [h] <;> norm_num

lemma t_803 : (803 : ℕ) - (803 : ℕ).totient = 83 := by
  have h : (803 : ℕ).totient = 720 := by
    rw [show (803 : ℕ) = 11 * (73) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (11) (73)),
      Nat.totient_prime (by norm_num : Nat.Prime 11),
      Nat.totient_prime (by norm_num : Nat.Prime 73)] <;> norm_num
  rw [h] <;> norm_num

lemma t_805 : (805 : ℕ) - (805 : ℕ).totient = 277 := by
  have h : (805 : ℕ).totient = 528 := by
    rw [show (805 : ℕ) = 5 * (7 * (23)) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5) (7 * (23))),
      Nat.totient_mul (by decide : Nat.Coprime (7) (23)),
      Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime (by norm_num : Nat.Prime 7),
      Nat.totient_prime (by norm_num : Nat.Prime 23)] <;> norm_num
  rw [h] <;> norm_num

lemma t_813 : (813 : ℕ) - (813 : ℕ).totient = 273 := by
  have h : (813 : ℕ).totient = 540 := by
    rw [show (813 : ℕ) = 3 * (271) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (271)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 271)] <;> norm_num
  rw [h] <;> norm_num

lemma t_837 : (837 : ℕ) - (837 : ℕ).totient = 297 := by
  have h : (837 : ℕ).totient = 540 := by
    rw [show (837 : ℕ) = 3^3 * (31) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^3) (31)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 3),
      Nat.totient_prime (by norm_num : Nat.Prime 31)] <;> norm_num
  rw [h] <;> norm_num

lemma t_841 : (841 : ℕ) - (841 : ℕ).totient = 29 := by
  have h : (841 : ℕ).totient = 812 := by
    rw [show (841 : ℕ) = 29^2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 29) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

lemma t_875 : (875 : ℕ) - (875 : ℕ).totient = 275 := by
  have h : (875 : ℕ).totient = 600 := by
    rw [show (875 : ℕ) = 5^3 * (7) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (5^3) (7)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num : 0 < 3),
      Nat.totient_prime (by norm_num : Nat.Prime 7)] <;> norm_num
  rw [h] <;> norm_num

lemma t_879 : (879 : ℕ) - (879 : ℕ).totient = 295 := by
  have h : (879 : ℕ).totient = 584 := by
    rw [show (879 : ℕ) = 3 * (293) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (293)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 293)] <;> norm_num
  rw [h] <;> norm_num

lemma t_909 : (909 : ℕ) - (909 : ℕ).totient = 309 := by
  have h : (909 : ℕ).totient = 600 := by
    rw [show (909 : ℕ) = 3^2 * (101) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3^2) (101)),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num : 0 < 2),
      Nat.totient_prime (by norm_num : Nat.Prime 101)] <;> norm_num
  rw [h] <;> norm_num

lemma t_933 : (933 : ℕ) - (933 : ℕ).totient = 313 := by
  have h : (933 : ℕ).totient = 620 := by
    rw [show (933 : ℕ) = 3 * (311) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (311)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 311)] <;> norm_num
  rw [h] <;> norm_num

lemma t_939 : (939 : ℕ) - (939 : ℕ).totient = 315 := by
  have h : (939 : ℕ).totient = 624 := by
    rw [show (939 : ℕ) = 3 * (313) by norm_num,
      Nat.totient_mul (by decide : Nat.Coprime (3) (313)),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 313)] <;> norm_num
  rw [h] <;> norm_num

lemma t_961 : (961 : ℕ) - (961 : ℕ).totient = 31 := by
  have h : (961 : ℕ).totient = 930 := by
    rw [show (961 : ℕ) = 31^2 by norm_num,
      Nat.totient_prime_pow (by norm_num : Nat.Prime 31) (by norm_num : 0 < 2)] <;> norm_num
  rw [h] <;> norm_num

end Aux

set_option maxHeartbeats 4000000 in
theorem OMA.solution :
    OMA.R_OeisA234246_conjecture_6_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven hnot
  interval_cases n
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨183, 23, ⟨91, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_183] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨305, 23, ⟨152, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_305] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨51, 24, ⟨25, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_51] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨45, 24, ⟨22, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_45] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨565, 22, ⟨282, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_565] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 24, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨81, 24, ⟨40, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_81] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 24, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨435, 20, ⟨217, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_435] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨93, 24, ⟨46, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_93] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨299, 24, ⟨149, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_299] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 24, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨99, 24, ⟨49, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_99] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨575, 22, ⟨287, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_575] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨123, 24, ⟨61, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_123] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨543, 21, ⟨271, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_543] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨551, 24, ⟨275, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_551] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨343, 24, ⟨171, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_343] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨279, 23, ⟨139, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_279] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨473, 24, ⟨236, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_473] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨303, 23, ⟨151, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_303] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨309, 23, ⟨154, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_309] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exfalso; exact hnot (by decide)
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 25, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨33, 25, ⟨16, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_33] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exfalso; exact hnot (by decide)
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨289, 25, ⟨144, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_289] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨51, 25, ⟨25, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_51] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨605, 22, ⟨302, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_605] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 24, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 25, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨115, 25, ⟨57, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_115] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exfalso; exact hnot (by decide)
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨369, 23, ⟨184, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_369] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨253, 25, ⟨126, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_253] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨393, 23, ⟨196, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_393] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨537, 22, ⟨268, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_537] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨581, 24, ⟨290, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_581] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨411, 23, ⟨205, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_411] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨123, 25, ⟨61, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_123] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨205, 25, ⟨102, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_205] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨385, 23, ⟨192, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_385] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨279, 24, ⟨139, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_279] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨235, 25, ⟨117, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_235] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨3, 26, ⟨1, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_3] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 25, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨515, 24, ⟨257, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_515] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨321, 24, ⟨160, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_321] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨21, 26, ⟨10, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_21] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 26, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨33, 26, ⟨16, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_33] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨435, 22, ⟨217, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_435] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨289, 26, ⟨144, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_289] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨91, 26, ⟨45, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_91] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨315, 23, ⟨157, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_315] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨625, 24, ⟨312, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_625] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 26, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨627, 21, ⟨313, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_627] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 26, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨537, 23, ⟨268, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_537] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨93, 26, ⟨46, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_93] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨299, 26, ⟨149, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_299] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 26, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨99, 26, ⟨49, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_99] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨377, 26, ⟨188, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_377] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨573, 23, ⟨286, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_573] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨117, 26, ⟨58, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_117] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨527, 26, ⟨263, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_527] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨343, 26, ⟨171, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_343] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨597, 23, ⟨298, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_597] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨473, 26, ⟨236, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_473] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨7, 27, ⟨3, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_7] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨321, 25, ⟨160, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_321] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨535, 25, ⟨267, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_535] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨177, 26, ⟨88, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_177] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨147, 26, ⟨73, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_147] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 27, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨169, 27, ⟨84, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_169] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨315, 24, ⟨157, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_315] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨671, 26, ⟨335, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_671] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 26, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨45, 27, ⟨22, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_45] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨737, 26, ⟨368, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_737] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨511, 26, ⟨255, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_511] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨543, 24, ⟨271, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_543] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 27, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨699, 23, ⟨349, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_699] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨411, 25, ⟨205, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_411] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨581, 26, ⟨290, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_581] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 27, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨567, 23, ⟨283, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_567] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨341, 27, ⟨170, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_341] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨123, 27, ⟨61, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_123] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨279, 26, ⟨139, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_279] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨527, 27, ⟨263, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_527] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨303, 26, ⟨151, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_303] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨309, 26, ⟨154, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_309] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨473, 27, ⟨236, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_473] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 27, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨3, 28, ⟨1, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_3] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨605, 25, ⟨302, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_605] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨177, 27, ⟨88, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_177] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨147, 27, ⟨73, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_147] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨413, 27, ⟨206, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_413] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨427, 27, ⟨213, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_427] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨669, 24, ⟨334, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_669] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨671, 27, ⟨335, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_671] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 27, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨369, 26, ⟨184, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_369] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨737, 27, ⟨368, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_737] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨393, 26, ⟨196, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_393] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 28, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨803, 27, ⟨401, by norm_num⟩, by omega, by decide, by rw [Aux.t_803] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨411, 26, ⟨205, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_411] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨567, 24, ⟨283, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_567] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨253, 28, ⟨126, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_253] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨75, 28, ⟨37, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_75] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨837, 23, ⟨418, by norm_num⟩, by omega, by decide, by rw [Aux.t_837] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨391, 28, ⟨195, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_391] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨753, 24, ⟨376, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_753] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨123, 28, ⟨61, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_123] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨205, 28, ⟨102, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_205] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨303, 27, ⟨151, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_303] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨735, 21, ⟨367, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_735] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨515, 27, ⟨257, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_515] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exfalso; exact hnot (by decide)
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 28, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨697, 28, ⟨348, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_697] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨759, 23, ⟨379, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_759] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨813, 24, ⟨406, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_813] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨539, 27, ⟨269, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_539] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨375, 26, ⟨187, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_375] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨21, 29, ⟨10, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_21] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 29, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨537, 26, ⟨268, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_537] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 28, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨289, 29, ⟨144, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_289] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨51, 29, ⟨25, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_51] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨575, 27, ⟨287, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_575] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨143, 29, ⟨71, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_143] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 29, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨285, 27, ⟨142, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_285] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 29, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨591, 26, ⟨295, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_591] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨93, 29, ⟨46, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_93] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨155, 29, ⟨77, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_155] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 29, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨99, 29, ⟨49, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_99] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨341, 29, ⟨170, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_341] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨435, 26, ⟨217, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_435] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨303, 28, ⟨151, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_303] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨551, 29, ⟨275, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_551] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨343, 29, ⟨171, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_343] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨321, 28, ⟨160, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_321] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨535, 28, ⟨267, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_535] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨175, 29, ⟨87, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_175] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨315, 27, ⟨157, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_315] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨779, 29, ⟨389, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_779] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨3, 30, ⟨1, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_3] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨147, 29, ⟨73, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_147] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨305, 29, ⟨152, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_305] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨537, 27, ⟨268, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_537] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨21, 30, ⟨10, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_21] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 30, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨33, 30, ⟨16, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_33] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨567, 26, ⟨283, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_567] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨289, 30, ⟨144, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_289] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨91, 30, ⟨45, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_91] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨45, 30, ⟨22, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_45] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨143, 30, ⟨71, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_143] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 30, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨81, 30, ⟨40, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_81] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 30, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨771, 26, ⟨385, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_771] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨933, 25, ⟨466, by norm_num⟩, by omega, by decide, by rw [Aux.t_933] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨155, 30, ⟨77, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_155] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 30, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨279, 29, ⟨139, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_279] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨341, 30, ⟨170, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_341] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨403, 30, ⟨201, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_403] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨117, 30, ⟨58, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_117] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨515, 29, ⟨257, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_515] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨321, 29, ⟨160, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_321] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨669, 27, ⟨334, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_669] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨713, 30, ⟨356, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_713] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 30, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨375, 28, ⟨187, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_375] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨779, 30, ⟨389, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_779] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨699, 27, ⟨349, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_699] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨3, 31, ⟨1, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_3] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨305, 30, ⟨152, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_305] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨427, 30, ⟨213, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_427] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨369, 29, ⟨184, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_369] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨671, 30, ⟨335, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_671] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 31, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨573, 28, ⟨286, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_573] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨737, 30, ⟨368, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_737] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨411, 29, ⟨205, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_411] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨285, 29, ⟨142, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_285] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨803, 30, ⟨401, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_803] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨385, 29, ⟨192, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_385] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨939, 26, ⟨469, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_939] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨581, 30, ⟨290, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_581] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨759, 26, ⟨379, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_759] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨453, 29, ⟨226, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_453] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨253, 31, ⟨126, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_253] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨75, 31, ⟨37, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_75] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨279, 30, ⟨139, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_279] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨391, 31, ⟨195, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_391] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨805, 27, ⟨402, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_805] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨309, 30, ⟨154, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_309] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨515, 30, ⟨257, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_515] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨321, 30, ⟨160, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_321] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨315, 29, ⟨157, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_315] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨235, 31, ⟨117, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_235] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨775, 29, ⟨387, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_775] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨699, 28, ⟨349, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_699] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨697, 31, ⟨348, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_697] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨879, 27, ⟨439, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_879] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨177, 31, ⟨88, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_177] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨625, 30, ⟨312, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_625] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨7, 32, ⟨3, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_7] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨369, 30, ⟨184, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_369] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exfalso; exact hnot (by decide)
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨573, 29, ⟨286, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_573] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 31, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 32, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨411, 30, ⟨205, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_411] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨285, 30, ⟨142, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_285] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨781, 31, ⟨390, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_781] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨385, 30, ⟨192, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_385] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨45, 32, ⟨22, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_45] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨143, 32, ⟨71, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_143] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨69, 32, ⟨34, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_69] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨453, 30, ⟨226, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_453] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨209, 32, ⟨104, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_209] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨961, 32, ⟨480, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_961] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨93, 32, ⟨46, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_93] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨155, 32, ⟨77, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_155] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨217, 32, ⟨108, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_217] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨99, 32, ⟨49, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_99] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨341, 32, ⟨170, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_341] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨123, 32, ⟨61, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_123] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨315, 30, ⟨157, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_315] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨527, 32, ⟨263, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_527] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨775, 30, ⟨387, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_775] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨879, 28, ⟨439, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_879] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨713, 32, ⟨356, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_713] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 32, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨543, 30, ⟨271, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_543] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨779, 32, ⟨389, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_779] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨177, 32, ⟨88, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_177] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨183, 32, ⟨91, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_183] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨413, 32, ⟨206, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_413] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨7, 33, ⟨3, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_7] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨393, 31, ⟨196, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_393] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨671, 32, ⟨335, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_671] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨771, 29, ⟨385, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_771] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨759, 28, ⟨379, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_759] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨121, 33, ⟨60, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_121] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨33, 33, ⟨16, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_33] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨765, 27, ⟨382, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_765] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨803, 32, ⟨401, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_803] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨51, 33, ⟨25, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_51] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨813, 29, ⟨406, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_813] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨875, 29, ⟨437, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_875] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨267, 32, ⟨133, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_267] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨81, 33, ⟨40, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_81] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨841, 33, ⟨420, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_841] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨961, 33, ⟨480, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_961] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨93, 33, ⟨46, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_93] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨299, 33, ⟨149, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_299] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨303, 32, ⟨151, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_303] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨99, 33, ⟨49, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_99] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨341, 33, ⟨170, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_341] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨699, 30, ⟨349, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_699] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨117, 33, ⟨58, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_117] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨527, 33, ⟨263, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_527] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨343, 33, ⟨171, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_343] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨567, 30, ⟨283, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_567] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨713, 33, ⟨356, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_713] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨159, 33, ⟨79, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_159] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨909, 29, ⟨454, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_909] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨625, 32, ⟨312, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_625] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨753, 30, ⟨376, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_753] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨147, 33, ⟨73, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_147] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨305, 33, ⟨152, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_305] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨393, 32, ⟨196, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_393] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨575, 32, ⟨287, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_575] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨671, 33, ⟨335, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_671] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨213, 33, ⟨106, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_213] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨627, 30, ⟨313, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_627] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨737, 33, ⟨368, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_737] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨511, 33, ⟨255, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_511] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨33, 34, ⟨16, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_33] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨875, 30, ⟨437, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_875] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨289, 34, ⟨144, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_289] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨453, 32, ⟨226, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_453] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨581, 33, ⟨290, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_581] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨267, 33, ⟨133, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_267] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨125, 34, ⟨62, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_125] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨115, 34, ⟨57, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_115] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨841, 34, ⟨420, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_841] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨605, 32, ⟨302, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_605] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨253, 34, ⟨126, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_253] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨75, 34, ⟨37, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_75] <;> omega⟩
  · exfalso; obtain ⟨k, hk⟩ := heven; omega
  · exact ⟨309, 33, ⟨154, by norm_num⟩, by omega, Aux.prime_of_gcd (by omega) (by omega) (by decide +kernel), by rw [Aux.t_309] <;> omega⟩
