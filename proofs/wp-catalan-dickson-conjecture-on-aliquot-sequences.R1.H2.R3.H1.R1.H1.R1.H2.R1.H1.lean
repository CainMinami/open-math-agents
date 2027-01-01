import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H2_R1

/-!
# A non-increasing aliquot step for every start from 157 through 306

Certify prime powers once, then combine coprime factors to compute each divisor sum.
Each increasing step points to a previously proved result for its larger successor.
This uses only the strict growth assumption, including for the start 276.
-/

-- Credit: @Qwert-ly

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences
open OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3

namespace Aliquot157To306

/-! ## Binary powers and Lucas certificates -/

-- Each bit costs one recursive call. The square is a single natural power.
private def powMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e => (a ^ (e % 2) * powMod p a k (e / 2) ^ 2) % p

private theorem cast_powMod (p a k e : ℕ) (he : e < 2 ^ k) :
    (powMod p a k e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing e with
  | zero =>
    have hz : e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he)
    rw [hz, powMod, Nat.cast_one, pow_zero]
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      rw [pow_succ] at he
      exact he
    rw [powMod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (e / 2) hhalf, ← pow_mul, ← pow_add, Nat.mul_comm (e / 2) 2, Nat.mod_add_div]

private theorem powerTest (p a k e : ℕ) (he : e < 2 ^ k) :
    (a : ZMod p) ^ e = 1 ↔ powMod p a k e % p = 1 % p := by
  have hone : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
  rw [← cast_powMod p a k e he, ← hone, ZMod.natCast_eq_natCast_iff']

-- Cover the prime divisors of a product without computing its prime factors in Lean.
private def Covers (p a k m : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → powMod p a k ((p - 1) / q) % p ≠ 1 % p

private theorem coverPower (p a k r : ℕ) {q : ℕ} (hq : q.Prime)
    (h : powMod p a k ((p - 1) / q) % p ≠ 1 % p) : Covers p a k (q ^ r) := by
  intro d hd hdvd
  have heq := (Nat.prime_dvd_prime_iff_eq hd hq).mp (hd.dvd_of_dvd_pow hdvd)
  subst d
  exact h

private theorem coverMul {p a k m n : ℕ} (hm : Covers p a k m) (hn : Covers p a k n) :
    Covers p a k (m * n) := by
  intro q hq hd
  exact (hq.dvd_mul.mp hd).elim (hm q hq) (hn q hq)

private theorem certifyPrime (p a k : ℕ) {m : ℕ} (hk : p - 1 < 2 ^ k)
    (ha : powMod p a k (p - 1) % p = 1 % p) (hs : Covers p a k m)
    (hm : m = p - 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ((powerTest p a k (p - 1) hk).mpr ha)
  intro q hq hd h
  have he := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) hk
  exact hs q hq (hm.symm ▸ hd) ((powerTest p a k ((p - 1) / q) he).mp h)

private theorem prime2 : Nat.Prime 2 := Nat.prime_two

private theorem prime3 : Nat.Prime 3 :=
  certifyPrime 3 2 2 (by decide +kernel) (by decide +kernel)
    (coverPower 3 2 2 1 prime2 (by decide +kernel)) rfl

private theorem prime5 : Nat.Prime 5 :=
  certifyPrime 5 2 3 (by decide +kernel) (by decide +kernel)
    (coverPower 5 2 3 2 prime2 (by decide +kernel)) rfl

private theorem prime7 : Nat.Prime 7 :=
  certifyPrime 7 3 3 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 7 3 3 1 prime2 (by decide +kernel))
      (coverPower 7 3 3 1 prime3 (by decide +kernel))) rfl

private theorem prime11 : Nat.Prime 11 :=
  certifyPrime 11 2 4 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 11 2 4 1 prime2 (by decide +kernel))
      (coverPower 11 2 4 1 prime5 (by decide +kernel))) rfl

private theorem prime13 : Nat.Prime 13 :=
  certifyPrime 13 2 4 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 13 2 4 2 prime2 (by decide +kernel))
      (coverPower 13 2 4 1 prime3 (by decide +kernel))) rfl

private theorem prime17 : Nat.Prime 17 :=
  certifyPrime 17 3 5 (by decide +kernel) (by decide +kernel)
    (coverPower 17 3 5 4 prime2 (by decide +kernel)) rfl

private theorem prime19 : Nat.Prime 19 :=
  certifyPrime 19 2 5 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 19 2 5 1 prime2 (by decide +kernel))
      (coverPower 19 2 5 2 prime3 (by decide +kernel))) rfl

private theorem prime23 : Nat.Prime 23 :=
  certifyPrime 23 5 5 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 23 5 5 1 prime2 (by decide +kernel))
      (coverPower 23 5 5 1 prime11 (by decide +kernel))) rfl

private theorem prime29 : Nat.Prime 29 :=
  certifyPrime 29 2 5 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 29 2 5 2 prime2 (by decide +kernel))
      (coverPower 29 2 5 1 prime7 (by decide +kernel))) rfl

private theorem prime31 : Nat.Prime 31 :=
  certifyPrime 31 3 5 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 31 3 5 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 31 3 5 1 prime3 (by decide +kernel))
        (coverPower 31 3 5 1 prime5 (by decide +kernel)))) rfl

private theorem prime37 : Nat.Prime 37 :=
  certifyPrime 37 2 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 37 2 6 2 prime2 (by decide +kernel))
      (coverPower 37 2 6 2 prime3 (by decide +kernel))) rfl

private theorem prime41 : Nat.Prime 41 :=
  certifyPrime 41 6 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 41 6 6 3 prime2 (by decide +kernel))
      (coverPower 41 6 6 1 prime5 (by decide +kernel))) rfl

private theorem prime43 : Nat.Prime 43 :=
  certifyPrime 43 3 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 43 3 6 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 43 3 6 1 prime3 (by decide +kernel))
        (coverPower 43 3 6 1 prime7 (by decide +kernel)))) rfl

private theorem prime47 : Nat.Prime 47 :=
  certifyPrime 47 5 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 47 5 6 1 prime2 (by decide +kernel))
      (coverPower 47 5 6 1 prime23 (by decide +kernel))) rfl

private theorem prime53 : Nat.Prime 53 :=
  certifyPrime 53 2 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 53 2 6 2 prime2 (by decide +kernel))
      (coverPower 53 2 6 1 prime13 (by decide +kernel))) rfl

private theorem prime59 : Nat.Prime 59 :=
  certifyPrime 59 2 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 59 2 6 1 prime2 (by decide +kernel))
      (coverPower 59 2 6 1 prime29 (by decide +kernel))) rfl

private theorem prime61 : Nat.Prime 61 :=
  certifyPrime 61 2 6 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 61 2 6 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 61 2 6 1 prime3 (by decide +kernel))
        (coverPower 61 2 6 1 prime5 (by decide +kernel)))) rfl

private theorem prime67 : Nat.Prime 67 :=
  certifyPrime 67 2 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 67 2 7 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 67 2 7 1 prime3 (by decide +kernel))
        (coverPower 67 2 7 1 prime11 (by decide +kernel)))) rfl

private theorem prime71 : Nat.Prime 71 :=
  certifyPrime 71 7 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 71 7 7 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 71 7 7 1 prime5 (by decide +kernel))
        (coverPower 71 7 7 1 prime7 (by decide +kernel)))) rfl

private theorem prime73 : Nat.Prime 73 :=
  certifyPrime 73 5 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 73 5 7 3 prime2 (by decide +kernel))
      (coverPower 73 5 7 2 prime3 (by decide +kernel))) rfl

private theorem prime79 : Nat.Prime 79 :=
  certifyPrime 79 3 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 79 3 7 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 79 3 7 1 prime3 (by decide +kernel))
        (coverPower 79 3 7 1 prime13 (by decide +kernel)))) rfl

private theorem prime83 : Nat.Prime 83 :=
  certifyPrime 83 2 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 83 2 7 1 prime2 (by decide +kernel))
      (coverPower 83 2 7 1 prime41 (by decide +kernel))) rfl

private theorem prime89 : Nat.Prime 89 :=
  certifyPrime 89 3 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 89 3 7 3 prime2 (by decide +kernel))
      (coverPower 89 3 7 1 prime11 (by decide +kernel))) rfl

private theorem prime97 : Nat.Prime 97 :=
  certifyPrime 97 5 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 97 5 7 5 prime2 (by decide +kernel))
      (coverPower 97 5 7 1 prime3 (by decide +kernel))) rfl

private theorem prime101 : Nat.Prime 101 :=
  certifyPrime 101 2 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 101 2 7 2 prime2 (by decide +kernel))
      (coverPower 101 2 7 2 prime5 (by decide +kernel))) rfl

private theorem prime103 : Nat.Prime 103 :=
  certifyPrime 103 5 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 103 5 7 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 103 5 7 1 prime3 (by decide +kernel))
        (coverPower 103 5 7 1 prime17 (by decide +kernel)))) rfl

private theorem prime107 : Nat.Prime 107 :=
  certifyPrime 107 2 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 107 2 7 1 prime2 (by decide +kernel))
      (coverPower 107 2 7 1 prime53 (by decide +kernel))) rfl

private theorem prime109 : Nat.Prime 109 :=
  certifyPrime 109 6 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 109 6 7 2 prime2 (by decide +kernel))
      (coverPower 109 6 7 3 prime3 (by decide +kernel))) rfl

private theorem prime113 : Nat.Prime 113 :=
  certifyPrime 113 3 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 113 3 7 4 prime2 (by decide +kernel))
      (coverPower 113 3 7 1 prime7 (by decide +kernel))) rfl

private theorem prime127 : Nat.Prime 127 :=
  certifyPrime 127 3 7 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 127 3 7 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 127 3 7 2 prime3 (by decide +kernel))
        (coverPower 127 3 7 1 prime7 (by decide +kernel)))) rfl

private theorem prime131 : Nat.Prime 131 :=
  certifyPrime 131 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 131 2 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 131 2 8 1 prime5 (by decide +kernel))
        (coverPower 131 2 8 1 prime13 (by decide +kernel)))) rfl

private theorem prime137 : Nat.Prime 137 :=
  certifyPrime 137 3 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 137 3 8 3 prime2 (by decide +kernel))
      (coverPower 137 3 8 1 prime17 (by decide +kernel))) rfl

private theorem prime139 : Nat.Prime 139 :=
  certifyPrime 139 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 139 2 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 139 2 8 1 prime3 (by decide +kernel))
        (coverPower 139 2 8 1 prime23 (by decide +kernel)))) rfl

private theorem prime149 : Nat.Prime 149 :=
  certifyPrime 149 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 149 2 8 2 prime2 (by decide +kernel))
      (coverPower 149 2 8 1 prime37 (by decide +kernel))) rfl

private theorem prime151 : Nat.Prime 151 :=
  certifyPrime 151 6 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 151 6 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 151 6 8 1 prime3 (by decide +kernel))
        (coverPower 151 6 8 2 prime5 (by decide +kernel)))) rfl

private theorem prime157 : Nat.Prime 157 :=
  certifyPrime 157 5 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 157 5 8 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 157 5 8 1 prime3 (by decide +kernel))
        (coverPower 157 5 8 1 prime13 (by decide +kernel)))) rfl

private theorem prime163 : Nat.Prime 163 :=
  certifyPrime 163 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 163 2 8 1 prime2 (by decide +kernel))
      (coverPower 163 2 8 4 prime3 (by decide +kernel))) rfl

private theorem prime167 : Nat.Prime 167 :=
  certifyPrime 167 5 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 167 5 8 1 prime2 (by decide +kernel))
      (coverPower 167 5 8 1 prime83 (by decide +kernel))) rfl

private theorem prime173 : Nat.Prime 173 :=
  certifyPrime 173 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 173 2 8 2 prime2 (by decide +kernel))
      (coverPower 173 2 8 1 prime43 (by decide +kernel))) rfl

private theorem prime179 : Nat.Prime 179 :=
  certifyPrime 179 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 179 2 8 1 prime2 (by decide +kernel))
      (coverPower 179 2 8 1 prime89 (by decide +kernel))) rfl

private theorem prime181 : Nat.Prime 181 :=
  certifyPrime 181 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 181 2 8 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 181 2 8 2 prime3 (by decide +kernel))
        (coverPower 181 2 8 1 prime5 (by decide +kernel)))) rfl

private theorem prime191 : Nat.Prime 191 :=
  certifyPrime 191 19 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 191 19 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 191 19 8 1 prime5 (by decide +kernel))
        (coverPower 191 19 8 1 prime19 (by decide +kernel)))) rfl

private theorem prime193 : Nat.Prime 193 :=
  certifyPrime 193 5 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 193 5 8 6 prime2 (by decide +kernel))
      (coverPower 193 5 8 1 prime3 (by decide +kernel))) rfl

private theorem prime197 : Nat.Prime 197 :=
  certifyPrime 197 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 197 2 8 2 prime2 (by decide +kernel))
      (coverPower 197 2 8 2 prime7 (by decide +kernel))) rfl

private theorem prime199 : Nat.Prime 199 :=
  certifyPrime 199 3 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 199 3 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 199 3 8 2 prime3 (by decide +kernel))
        (coverPower 199 3 8 1 prime11 (by decide +kernel)))) rfl

private theorem prime211 : Nat.Prime 211 :=
  certifyPrime 211 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 211 2 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 211 2 8 1 prime3 (by decide +kernel))
        (coverMul
          (coverPower 211 2 8 1 prime5 (by decide +kernel))
          (coverPower 211 2 8 1 prime7 (by decide +kernel))))) rfl

private theorem prime223 : Nat.Prime 223 :=
  certifyPrime 223 3 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 223 3 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 223 3 8 1 prime3 (by decide +kernel))
        (coverPower 223 3 8 1 prime37 (by decide +kernel)))) rfl

private theorem prime227 : Nat.Prime 227 :=
  certifyPrime 227 2 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 227 2 8 1 prime2 (by decide +kernel))
      (coverPower 227 2 8 1 prime113 (by decide +kernel))) rfl

private theorem prime229 : Nat.Prime 229 :=
  certifyPrime 229 6 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 229 6 8 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 229 6 8 1 prime3 (by decide +kernel))
        (coverPower 229 6 8 1 prime19 (by decide +kernel)))) rfl

private theorem prime233 : Nat.Prime 233 :=
  certifyPrime 233 3 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 233 3 8 3 prime2 (by decide +kernel))
      (coverPower 233 3 8 1 prime29 (by decide +kernel))) rfl

private theorem prime239 : Nat.Prime 239 :=
  certifyPrime 239 7 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 239 7 8 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 239 7 8 1 prime7 (by decide +kernel))
        (coverPower 239 7 8 1 prime17 (by decide +kernel)))) rfl

private theorem prime241 : Nat.Prime 241 :=
  certifyPrime 241 7 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 241 7 8 4 prime2 (by decide +kernel))
      (coverMul
        (coverPower 241 7 8 1 prime3 (by decide +kernel))
        (coverPower 241 7 8 1 prime5 (by decide +kernel)))) rfl

private theorem prime251 : Nat.Prime 251 :=
  certifyPrime 251 6 8 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 251 6 8 1 prime2 (by decide +kernel))
      (coverPower 251 6 8 3 prime5 (by decide +kernel))) rfl

private theorem prime257 : Nat.Prime 257 :=
  certifyPrime 257 3 9 (by decide +kernel) (by decide +kernel)
    (coverPower 257 3 9 8 prime2 (by decide +kernel)) rfl

private theorem prime263 : Nat.Prime 263 :=
  certifyPrime 263 5 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 263 5 9 1 prime2 (by decide +kernel))
      (coverPower 263 5 9 1 prime131 (by decide +kernel))) rfl

private theorem prime269 : Nat.Prime 269 :=
  certifyPrime 269 2 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 269 2 9 2 prime2 (by decide +kernel))
      (coverPower 269 2 9 1 prime67 (by decide +kernel))) rfl

private theorem prime271 : Nat.Prime 271 :=
  certifyPrime 271 6 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 271 6 9 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 271 6 9 3 prime3 (by decide +kernel))
        (coverPower 271 6 9 1 prime5 (by decide +kernel)))) rfl

private theorem prime277 : Nat.Prime 277 :=
  certifyPrime 277 5 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 277 5 9 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 277 5 9 1 prime3 (by decide +kernel))
        (coverPower 277 5 9 1 prime23 (by decide +kernel)))) rfl

private theorem prime281 : Nat.Prime 281 :=
  certifyPrime 281 3 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 281 3 9 3 prime2 (by decide +kernel))
      (coverMul
        (coverPower 281 3 9 1 prime5 (by decide +kernel))
        (coverPower 281 3 9 1 prime7 (by decide +kernel)))) rfl

private theorem prime283 : Nat.Prime 283 :=
  certifyPrime 283 3 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 283 3 9 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 283 3 9 1 prime3 (by decide +kernel))
        (coverPower 283 3 9 1 prime47 (by decide +kernel)))) rfl

private theorem prime293 : Nat.Prime 293 :=
  certifyPrime 293 2 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 293 2 9 2 prime2 (by decide +kernel))
      (coverPower 293 2 9 1 prime73 (by decide +kernel))) rfl

private theorem prime311 : Nat.Prime 311 :=
  certifyPrime 311 17 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 311 17 9 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 311 17 9 1 prime5 (by decide +kernel))
        (coverPower 311 17 9 1 prime31 (by decide +kernel)))) rfl

private theorem prime317 : Nat.Prime 317 :=
  certifyPrime 317 2 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 317 2 9 2 prime2 (by decide +kernel))
      (coverPower 317 2 9 1 prime79 (by decide +kernel))) rfl

private theorem prime379 : Nat.Prime 379 :=
  certifyPrime 379 2 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 379 2 9 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 379 2 9 3 prime3 (by decide +kernel))
        (coverPower 379 2 9 1 prime7 (by decide +kernel)))) rfl

private theorem prime461 : Nat.Prime 461 :=
  certifyPrime 461 2 9 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 461 2 9 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 461 2 9 1 prime5 (by decide +kernel))
        (coverPower 461 2 9 1 prime23 (by decide +kernel)))) rfl

private theorem prime557 : Nat.Prime 557 :=
  certifyPrime 557 2 10 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 557 2 10 2 prime2 (by decide +kernel))
      (coverPower 557 2 10 1 prime139 (by decide +kernel))) rfl

private theorem prime577 : Nat.Prime 577 :=
  certifyPrime 577 5 10 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 577 5 10 6 prime2 (by decide +kernel))
      (coverPower 577 5 10 2 prime3 (by decide +kernel))) rfl

private theorem prime877 : Nat.Prime 877 :=
  certifyPrime 877 2 10 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 877 2 10 2 prime2 (by decide +kernel))
      (coverMul
        (coverPower 877 2 10 1 prime3 (by decide +kernel))
        (coverPower 877 2 10 1 prime73 (by decide +kernel)))) rfl

private theorem prime947 : Nat.Prime 947 :=
  certifyPrime 947 2 10 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 947 2 10 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 947 2 10 1 prime11 (by decide +kernel))
        (coverPower 947 2 10 1 prime43 (by decide +kernel)))) rfl

private theorem prime1009 : Nat.Prime 1009 :=
  certifyPrime 1009 11 10 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 1009 11 10 4 prime2 (by decide +kernel))
      (coverMul
        (coverPower 1009 11 10 2 prime3 (by decide +kernel))
        (coverPower 1009 11 10 1 prime7 (by decide +kernel)))) rfl

private theorem prime1123 : Nat.Prime 1123 :=
  certifyPrime 1123 2 11 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 1123 2 11 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 1123 2 11 1 prime3 (by decide +kernel))
        (coverMul
          (coverPower 1123 2 11 1 prime11 (by decide +kernel))
          (coverPower 1123 2 11 1 prime17 (by decide +kernel))))) rfl

private theorem prime1171 : Nat.Prime 1171 :=
  certifyPrime 1171 2 11 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 1171 2 11 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 1171 2 11 2 prime3 (by decide +kernel))
        (coverMul
          (coverPower 1171 2 11 1 prime5 (by decide +kernel))
          (coverPower 1171 2 11 1 prime13 (by decide +kernel))))) rfl

private theorem prime1321 : Nat.Prime 1321 :=
  certifyPrime 1321 13 11 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 1321 13 11 3 prime2 (by decide +kernel))
      (coverMul
        (coverPower 1321 13 11 1 prime3 (by decide +kernel))
        (coverMul
          (coverPower 1321 13 11 1 prime5 (by decide +kernel))
          (coverPower 1321 13 11 1 prime11 (by decide +kernel))))) rfl

private theorem prime1361 : Nat.Prime 1361 :=
  certifyPrime 1361 3 11 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 1361 3 11 4 prime2 (by decide +kernel))
      (coverMul
        (coverPower 1361 3 11 1 prime5 (by decide +kernel))
        (coverPower 1361 3 11 1 prime17 (by decide +kernel)))) rfl

private theorem prime3121 : Nat.Prime 3121 :=
  certifyPrime 3121 7 12 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 3121 7 12 4 prime2 (by decide +kernel))
      (coverMul
        (coverPower 3121 7 12 1 prime3 (by decide +kernel))
        (coverMul
          (coverPower 3121 7 12 1 prime5 (by decide +kernel))
          (coverPower 3121 7 12 1 prime13 (by decide +kernel))))) rfl

private theorem prime4457 : Nat.Prime 4457 :=
  certifyPrime 4457 3 13 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 4457 3 13 3 prime2 (by decide +kernel))
      (coverPower 4457 3 13 1 prime557 (by decide +kernel))) rfl

private theorem prime14081 : Nat.Prime 14081 :=
  certifyPrime 14081 3 14 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 14081 3 14 8 prime2 (by decide +kernel))
      (coverMul
        (coverPower 14081 3 14 1 prime5 (by decide +kernel))
        (coverPower 14081 3 14 1 prime11 (by decide +kernel)))) rfl

private theorem prime122299 : Nat.Prime 122299 :=
  certifyPrime 122299 2 17 (by decide +kernel) (by decide +kernel)
    (coverMul
      (coverPower 122299 2 17 1 prime2 (by decide +kernel))
      (coverMul
        (coverPower 122299 2 17 1 prime3 (by decide +kernel))
        (coverMul
          (coverPower 122299 2 17 1 prime11 (by decide +kernel))
          (coverMul
            (coverPower 122299 2 17 1 prime17 (by decide +kernel))
            (coverPower 122299 2 17 1 prime109 (by decide +kernel)))))) rfl

/-! ## Divisor sums from certified prime powers -/

private def SumAt (n s : ℕ) : Prop := (∑ d ∈ n.divisors, d) = s

private theorem primeSum {p : ℕ} (hp : p.Prime) (k s : ℕ)
    (h : (p - 1) * s = p ^ (k + 1) - 1) : SumAt (p ^ k) s := by
  unfold SumAt
  rw [sum_divisors_prime_pow hp]
  exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt)
    ((geom_sum_prime_pow hp.one_le k).trans h.symm)

private theorem mulSum {a b s t : ℕ} (ha : SumAt a s) (hb : SumAt b t)
    (h : Nat.gcd a b = 1) : SumAt (a * b) (s * t) := by
  unfold SumAt at *
  rw [sum_divisors_mul_of_coprime (Nat.coprime_iff_gcd_eq_one.mpr h), ha, hb]

private theorem sum2 : SumAt 2 3 := primeSum prime2 1 3 rfl
private theorem sum3 : SumAt 3 4 := primeSum prime3 1 4 rfl
private theorem sum4 : SumAt 4 7 := primeSum prime2 2 7 rfl
private theorem sum5 : SumAt 5 6 := primeSum prime5 1 6 rfl
private theorem sum7 : SumAt 7 8 := primeSum prime7 1 8 rfl
private theorem sum8 : SumAt 8 15 := primeSum prime2 3 15 rfl
private theorem sum9 : SumAt 9 13 := primeSum prime3 2 13 rfl
private theorem sum11 : SumAt 11 12 := primeSum prime11 1 12 rfl
private theorem sum13 : SumAt 13 14 := primeSum prime13 1 14 rfl
private theorem sum16 : SumAt 16 31 := primeSum prime2 4 31 rfl
private theorem sum17 : SumAt 17 18 := primeSum prime17 1 18 rfl
private theorem sum19 : SumAt 19 20 := primeSum prime19 1 20 rfl
private theorem sum23 : SumAt 23 24 := primeSum prime23 1 24 rfl
private theorem sum25 : SumAt 25 31 := primeSum prime5 2 31 rfl
private theorem sum27 : SumAt 27 40 := primeSum prime3 3 40 rfl
private theorem sum29 : SumAt 29 30 := primeSum prime29 1 30 rfl
private theorem sum31 : SumAt 31 32 := primeSum prime31 1 32 rfl
private theorem sum32 : SumAt 32 63 := primeSum prime2 5 63 rfl
private theorem sum37 : SumAt 37 38 := primeSum prime37 1 38 rfl
private theorem sum41 : SumAt 41 42 := primeSum prime41 1 42 rfl
private theorem sum43 : SumAt 43 44 := primeSum prime43 1 44 rfl
private theorem sum47 : SumAt 47 48 := primeSum prime47 1 48 rfl
private theorem sum49 : SumAt 49 57 := primeSum prime7 2 57 rfl
private theorem sum53 : SumAt 53 54 := primeSum prime53 1 54 rfl
private theorem sum59 : SumAt 59 60 := primeSum prime59 1 60 rfl
private theorem sum61 : SumAt 61 62 := primeSum prime61 1 62 rfl
private theorem sum64 : SumAt 64 127 := primeSum prime2 6 127 rfl
private theorem sum67 : SumAt 67 68 := primeSum prime67 1 68 rfl
private theorem sum71 : SumAt 71 72 := primeSum prime71 1 72 rfl
private theorem sum73 : SumAt 73 74 := primeSum prime73 1 74 rfl
private theorem sum79 : SumAt 79 80 := primeSum prime79 1 80 rfl
private theorem sum81 : SumAt 81 121 := primeSum prime3 4 121 rfl
private theorem sum83 : SumAt 83 84 := primeSum prime83 1 84 rfl
private theorem sum89 : SumAt 89 90 := primeSum prime89 1 90 rfl
private theorem sum97 : SumAt 97 98 := primeSum prime97 1 98 rfl
private theorem sum101 : SumAt 101 102 := primeSum prime101 1 102 rfl
private theorem sum103 : SumAt 103 104 := primeSum prime103 1 104 rfl
private theorem sum107 : SumAt 107 108 := primeSum prime107 1 108 rfl
private theorem sum109 : SumAt 109 110 := primeSum prime109 1 110 rfl
private theorem sum113 : SumAt 113 114 := primeSum prime113 1 114 rfl
private theorem sum121 : SumAt 121 133 := primeSum prime11 2 133 rfl
private theorem sum125 : SumAt 125 156 := primeSum prime5 3 156 rfl
private theorem sum127 : SumAt 127 128 := primeSum prime127 1 128 rfl
private theorem sum128 : SumAt 128 255 := primeSum prime2 7 255 rfl
private theorem sum131 : SumAt 131 132 := primeSum prime131 1 132 rfl
private theorem sum137 : SumAt 137 138 := primeSum prime137 1 138 rfl
private theorem sum139 : SumAt 139 140 := primeSum prime139 1 140 rfl
private theorem sum149 : SumAt 149 150 := primeSum prime149 1 150 rfl
private theorem sum151 : SumAt 151 152 := primeSum prime151 1 152 rfl
private theorem sum157 : SumAt 157 158 := primeSum prime157 1 158 rfl
private theorem sum163 : SumAt 163 164 := primeSum prime163 1 164 rfl
private theorem sum167 : SumAt 167 168 := primeSum prime167 1 168 rfl
private theorem sum169 : SumAt 169 183 := primeSum prime13 2 183 rfl
private theorem sum173 : SumAt 173 174 := primeSum prime173 1 174 rfl
private theorem sum179 : SumAt 179 180 := primeSum prime179 1 180 rfl
private theorem sum181 : SumAt 181 182 := primeSum prime181 1 182 rfl
private theorem sum191 : SumAt 191 192 := primeSum prime191 1 192 rfl
private theorem sum193 : SumAt 193 194 := primeSum prime193 1 194 rfl
private theorem sum197 : SumAt 197 198 := primeSum prime197 1 198 rfl
private theorem sum199 : SumAt 199 200 := primeSum prime199 1 200 rfl
private theorem sum211 : SumAt 211 212 := primeSum prime211 1 212 rfl
private theorem sum223 : SumAt 223 224 := primeSum prime223 1 224 rfl
private theorem sum227 : SumAt 227 228 := primeSum prime227 1 228 rfl
private theorem sum229 : SumAt 229 230 := primeSum prime229 1 230 rfl
private theorem sum233 : SumAt 233 234 := primeSum prime233 1 234 rfl
private theorem sum239 : SumAt 239 240 := primeSum prime239 1 240 rfl
private theorem sum241 : SumAt 241 242 := primeSum prime241 1 242 rfl
private theorem sum243 : SumAt 243 364 := primeSum prime3 5 364 rfl
private theorem sum251 : SumAt 251 252 := primeSum prime251 1 252 rfl
private theorem sum256 : SumAt 256 511 := primeSum prime2 8 511 rfl
private theorem sum257 : SumAt 257 258 := primeSum prime257 1 258 rfl
private theorem sum263 : SumAt 263 264 := primeSum prime263 1 264 rfl
private theorem sum269 : SumAt 269 270 := primeSum prime269 1 270 rfl
private theorem sum271 : SumAt 271 272 := primeSum prime271 1 272 rfl
private theorem sum277 : SumAt 277 278 := primeSum prime277 1 278 rfl
private theorem sum281 : SumAt 281 282 := primeSum prime281 1 282 rfl
private theorem sum283 : SumAt 283 284 := primeSum prime283 1 284 rfl
private theorem sum289 : SumAt 289 307 := primeSum prime17 2 307 rfl
private theorem sum293 : SumAt 293 294 := primeSum prime293 1 294 rfl
private theorem sum311 : SumAt 311 312 := primeSum prime311 1 312 rfl
private theorem sum317 : SumAt 317 318 := primeSum prime317 1 318 rfl
private theorem sum343 : SumAt 343 400 := primeSum prime7 3 400 rfl
private theorem sum379 : SumAt 379 380 := primeSum prime379 1 380 rfl
private theorem sum461 : SumAt 461 462 := primeSum prime461 1 462 rfl
private theorem sum577 : SumAt 577 578 := primeSum prime577 1 578 rfl
private theorem sum877 : SumAt 877 878 := primeSum prime877 1 878 rfl
private theorem sum947 : SumAt 947 948 := primeSum prime947 1 948 rfl
private theorem sum1009 : SumAt 1009 1010 := primeSum prime1009 1 1010 rfl
private theorem sum1123 : SumAt 1123 1124 := primeSum prime1123 1 1124 rfl
private theorem sum1171 : SumAt 1171 1172 := primeSum prime1171 1 1172 rfl
private theorem sum1321 : SumAt 1321 1322 := primeSum prime1321 1 1322 rfl
private theorem sum1361 : SumAt 1361 1362 := primeSum prime1361 1 1362 rfl
private theorem sum2209 : SumAt 2209 2257 := primeSum prime47 2 2257 rfl
private theorem sum3121 : SumAt 3121 3122 := primeSum prime3121 1 3122 rfl
private theorem sum3481 : SumAt 3481 3541 := primeSum prime59 2 3541 rfl
private theorem sum4457 : SumAt 4457 4458 := primeSum prime4457 1 4458 rfl
private theorem sum14081 : SumAt 14081 14082 := primeSum prime14081 1 14082 rfl
private theorem sum122299 : SumAt 122299 122300 := primeSum prime122299 1 122300 rfl

/-! ## Descending table of orbit proofs -/

private def Stops (n : ℕ) : Prop :=
  ¬ ∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n

-- The two equalities check the input factorization and the claimed successor.
private theorem checkStep (n m : ℕ) {x s : ℕ} (hs : SumAt x s) (hx : x = n)
    (he : s = m + n) (hn : 0 < n) (tail : m ≤ n ∨ Stops m) : Stops n := by
  subst x
  unfold SumAt at hs
  have step : aliquot n = m :=
    Nat.add_right_cancel ((aliquot_add_self hn).trans (hs.trans he))
  intro grow
  have first : n < aliquot n := grow 0
  have rest : ∀ t : ℕ, aliquot^[t] (aliquot n) < aliquot^[t + 1] (aliquot n) :=
    fun t => grow (t + 1)
  rw [step] at first rest
  exact tail.elim (fun h => (not_lt_of_ge h) first) (fun h => h rest)

private theorem stop2109796 : Stops 2109796 :=
  checkStep 2109796 1889486 (mulSum (mulSum sum4 sum169 rfl) sum3121 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop1956812 : Stops 1956812 :=
  checkStep 1956812 2109796 (mulSum (mulSum (mulSum sum4 sum121 rfl) sum13 rfl) sum311 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2109796)

private theorem stop1467588 : Stops 1467588 :=
  checkStep 1467588 1956812 (mulSum (mulSum sum4 sum3 rfl) sum122299 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1956812)

private theorem stop1077612 : Stops 1077612 :=
  checkStep 1077612 1467588 (mulSum (mulSum (mulSum sum4 sum3 rfl) sum89 rfl) sum1009 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1467588)

private theorem stop647748 : Stops 647748 :=
  checkStep 647748 1077612 (mulSum (mulSum (mulSum sum4 sum9 rfl) sum19 rfl) sum947 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1077612)

private theorem stop295740 : Stops 295740 :=
  checkStep 295740 647748 (mulSum (mulSum (mulSum (mulSum sum4 sum9 rfl) sum5 rfl) sum31 rfl) sum53 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop647748)

private theorem stop253458 : Stops 253458 :=
  checkStep 253458 295740 (mulSum (mulSum sum2 sum9 rfl) sum14081 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop295740)

private theorem stop171486 : Stops 171486 :=
  checkStep 171486 253458 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum7 rfl) sum1361 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop253458)

private theorem stop110754 : Stops 110754 :=
  checkStep 110754 171486 (mulSum (mulSum (mulSum sum2 sum27 rfl) sum7 rfl) sum293 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop171486)

private theorem stop77406 : Stops 77406 :=
  checkStep 77406 110754 (mulSum (mulSum (mulSum (mulSum sum2 sum3 rfl) sum7 rfl) sum19 rfl) sum97 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop110754)

private theorem stop63234 : Stops 63234 :=
  checkStep 63234 77406 (mulSum (mulSum sum2 sum27 rfl) sum1171 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop77406)

private theorem stop40446 : Stops 40446 :=
  checkStep 40446 63234 (mulSum (mulSum (mulSum sum2 sum27 rfl) sum7 rfl) sum107 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop63234)

private theorem stop32571 : Stops 32571 :=
  checkStep 32571 27333 (mulSum (mulSum (mulSum sum9 sum7 rfl) sum11 rfl) sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop26754 : Stops 26754 :=
  checkStep 26754 40446 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum343 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop40446)

private theorem stop26742 : Stops 26742 :=
  checkStep 26742 26754 (mulSum (mulSum sum2 sum3 rfl) sum4457 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop26754)

private theorem stop25098 : Stops 25098 :=
  checkStep 25098 26742 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum47 rfl) sum89 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop26742)

private theorem stop24748 : Stops 24748 :=
  checkStep 24748 20612 (mulSum (mulSum sum4 sum23 rfl) sum269 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop22460 : Stops 22460 :=
  checkStep 22460 24748 (mulSum (mulSum sum4 sum5 rfl) sum1123 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop24748)

private theorem stop21606 : Stops 21606 :=
  checkStep 21606 25098 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum13 rfl) sum277 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop25098)

private theorem stop20886 : Stops 20886 :=
  checkStep 20886 21606 (mulSum (mulSum sum2 sum3 rfl) sum3481 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop21606)

private theorem stop19434 : Stops 19434 :=
  checkStep 19434 20886 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum41 rfl) sum79 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop20886)

private theorem stop17860 : Stops 17860 :=
  checkStep 17860 22460 (mulSum (mulSum (mulSum sum4 sum5 rfl) sum19 rfl) sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop22460)

private theorem stop14112 : Stops 14112 :=
  checkStep 14112 32571 (mulSum (mulSum sum32 sum9 rfl) sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop32571)

private theorem stop14060 : Stops 14060 :=
  checkStep 14060 17860 (mulSum (mulSum (mulSum sum4 sum5 rfl) sum19 rfl) sum37 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop17860)

private theorem stop13830 : Stops 13830 :=
  checkStep 13830 19434 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum5 rfl) sum461 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop19434)

private theorem stop13254 : Stops 13254 :=
  checkStep 13254 13830 (mulSum (mulSum sum2 sum3 rfl) sum2209 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop13830)

private theorem stop12753 : Stops 12753 :=
  checkStep 12753 7267 (mulSum (mulSum sum9 sum13 rfl) sum109 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop12736 : Stops 12736 :=
  checkStep 12736 12664 (mulSum sum64 sum199 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop11540 : Stops 11540 :=
  checkStep 11540 12736 (mulSum (mulSum sum4 sum5 rfl) sum577 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop12736)

private theorem stop10746 : Stops 10746 :=
  checkStep 10746 13254 (mulSum (mulSum sum2 sum27 rfl) sum199 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop13254)

private theorem stop10524 : Stops 10524 :=
  checkStep 10524 14060 (mulSum (mulSum sum4 sum3 rfl) sum877 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop14060)

private theorem stop7938 : Stops 7938 :=
  checkStep 7938 12753 (mulSum (mulSum sum2 sum81 rfl) sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop12753)

private theorem stop7926 : Stops 7926 :=
  checkStep 7926 7938 (mulSum (mulSum sum2 sum3 rfl) sum1321 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop7938)

private theorem stop7650 : Stops 7650 :=
  checkStep 7650 14112 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum25 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop14112)

private theorem stop6954 : Stops 6954 :=
  checkStep 6954 7926 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum19 rfl) sum61 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop7926)

private theorem stop6570 : Stops 6570 :=
  checkStep 6570 10746 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum5 rfl) sum73 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop10746)

private theorem stop6192 : Stops 6192 :=
  checkStep 6192 11540 (mulSum (mulSum sum16 sum9 rfl) sum43 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop11540)

private theorem stop5598 : Stops 5598 :=
  checkStep 5598 6570 (mulSum (mulSum sum2 sum9 rfl) sum311 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop6570)

private theorem stop5334 : Stops 5334 :=
  checkStep 5334 6954 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum7 rfl) sum127 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop6954)

private theorem stop5100 : Stops 5100 :=
  checkStep 5100 10524 (mulSum (mulSum (mulSum sum4 sum3 rfl) sum25 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop10524)

private theorem stop4698 : Stops 4698 :=
  checkStep 4698 6192 (mulSum (mulSum sum2 sum81 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop6192)

private theorem stop3804 : Stops 3804 :=
  checkStep 3804 5100 (mulSum (mulSum sum4 sum3 rfl) sum317 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop5100)

private theorem stop3790 : Stops 3790 :=
  checkStep 3790 3050 (mulSum (mulSum sum2 sum5 rfl) sum379 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop3770 : Stops 3770 :=
  checkStep 3770 3790 (mulSum (mulSum (mulSum sum2 sum5 rfl) sum13 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop3790)

private theorem stop3762 : Stops 3762 :=
  checkStep 3762 5598 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum11 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop5598)

private theorem stop3240 : Stops 3240 :=
  checkStep 3240 7650 (mulSum (mulSum sum8 sum81 rfl) sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop7650)

private theorem stop2790 : Stops 2790 :=
  checkStep 2790 4698 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum5 rfl) sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop4698)

private theorem stop2730 : Stops 2730 :=
  checkStep 2730 5334 (mulSum (mulSum (mulSum (mulSum sum2 sum3 rfl) sum5 rfl) sum7 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop5334)

private theorem stop2358 : Stops 2358 :=
  checkStep 2358 2790 (mulSum (mulSum sum2 sum9 rfl) sum131 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2790)

private theorem stop2244 : Stops 2244 :=
  checkStep 2244 3804 (mulSum (mulSum (mulSum sum4 sum3 rfl) sum11 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop3804)

private theorem stop2216 : Stops 2216 :=
  checkStep 2216 1954 (mulSum sum8 sum277 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop2088 : Stops 2088 :=
  checkStep 2088 3762 (mulSum (mulSum sum8 sum9 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop3762)

private theorem stop1968 : Stops 1968 :=
  checkStep 1968 3240 (mulSum (mulSum sum16 sum3 rfl) sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop3240)

private theorem stop1872 : Stops 1872 :=
  checkStep 1872 3770 (mulSum (mulSum sum16 sum9 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop3770)

private theorem stop1638 : Stops 1638 :=
  checkStep 1638 2730 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum7 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2730)

private theorem stop1386 : Stops 1386 :=
  checkStep 1386 2358 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum7 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2358)

private theorem stop1374 : Stops 1374 :=
  checkStep 1374 1386 (mulSum (mulSum sum2 sum3 rfl) sum229 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1386)

private theorem stop1242 : Stops 1242 :=
  checkStep 1242 1638 (mulSum (mulSum sum2 sum27 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1638)

private theorem stop1196 : Stops 1196 :=
  checkStep 1196 1156 (mulSum (mulSum sum4 sum13 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop1176 : Stops 1176 :=
  checkStep 1176 2244 (mulSum (mulSum sum8 sum3 rfl) sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2244)

private theorem stop1104 : Stops 1104 :=
  checkStep 1104 1872 (mulSum (mulSum sum16 sum3 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1872)

private theorem stop1056 : Stops 1056 :=
  checkStep 1056 1968 (mulSum (mulSum sum32 sum3 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1968)

private theorem stop1026 : Stops 1026 :=
  checkStep 1026 1374 (mulSum (mulSum sum2 sum27 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1374)

private theorem stop1008 : Stops 1008 :=
  checkStep 1008 2216 (mulSum (mulSum sum16 sum9 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2216)

private theorem stop960 : Stops 960 :=
  checkStep 960 2088 (mulSum (mulSum sum64 sum3 rfl) sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop2088)

private theorem stop890 : Stops 890 :=
  checkStep 890 730 (mulSum (mulSum sum2 sum5 rfl) sum89 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop876 : Stops 876 :=
  checkStep 876 1196 (mulSum (mulSum sum4 sum3 rfl) sum73 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1196)

private theorem stop846 : Stops 846 :=
  checkStep 846 1026 (mulSum (mulSum sum2 sum9 rfl) sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1026)

private theorem stop759 : Stops 759 :=
  checkStep 759 393 (mulSum (mulSum sum3 sum11 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop744 : Stops 744 :=
  checkStep 744 1176 (mulSum (mulSum sum8 sum3 rfl) sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1176)

private theorem stop696 : Stops 696 :=
  checkStep 696 1104 (mulSum (mulSum sum8 sum3 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1104)

private theorem stop640 : Stops 640 :=
  checkStep 640 890 (mulSum sum128 sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop890)

private theorem stop636 : Stops 636 :=
  checkStep 636 876 (mulSum (mulSum sum4 sum3 rfl) sum53 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop876)

private theorem stop630 : Stops 630 :=
  checkStep 630 1242 (mulSum (mulSum (mulSum sum2 sum9 rfl) sum5 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1242)

private theorem stop618 : Stops 618 :=
  checkStep 618 630 (mulSum (mulSum sum2 sum3 rfl) sum103 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop630)

private theorem stop594 : Stops 594 :=
  checkStep 594 846 (mulSum (mulSum sum2 sum27 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop846)

private theorem stop588 : Stops 588 :=
  checkStep 588 1008 (mulSum (mulSum sum4 sum3 rfl) sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1008)

private theorem stop582 : Stops 582 :=
  checkStep 582 594 (mulSum (mulSum sum2 sum3 rfl) sum97 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop594)

private theorem stop568 : Stops 568 :=
  checkStep 568 512 (mulSum sum8 sum71 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop532 : Stops 532 :=
  checkStep 532 588 (mulSum (mulSum sum4 sum7 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop588)

private theorem stop531 : Stops 531 :=
  checkStep 531 249 (mulSum sum9 sum59 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop528 : Stops 528 :=
  checkStep 528 960 (mulSum (mulSum sum16 sum3 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop960)

private theorem stop504 : Stops 504 :=
  checkStep 504 1056 (mulSum (mulSum sum8 sum9 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop1056)

private theorem stop476 : Stops 476 :=
  checkStep 476 532 (mulSum (mulSum sum4 sum7 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop532)

private theorem stop456 : Stops 456 :=
  checkStep 456 744 (mulSum (mulSum sum8 sum3 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop744)

private theorem stop450 : Stops 450 :=
  checkStep 450 759 (mulSum (mulSum sum2 sum9 rfl) sum25 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop759)

private theorem stop440 : Stops 440 :=
  checkStep 440 640 (mulSum (mulSum sum8 sum5 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop640)

private theorem stop396 : Stops 396 :=
  checkStep 396 696 (mulSum (mulSum sum4 sum9 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop696)

private theorem stop390 : Stops 390 :=
  checkStep 390 618 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum5 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop618)

private theorem stop384 : Stops 384 :=
  checkStep 384 636 (mulSum sum128 sum3 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop636)

private theorem stop378 : Stops 378 :=
  checkStep 378 582 (mulSum (mulSum sum2 sum27 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop582)

private theorem stop366 : Stops 366 :=
  checkStep 366 378 (mulSum (mulSum sum2 sum3 rfl) sum61 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop378)

private theorem stop332 : Stops 332 :=
  checkStep 332 256 (mulSum sum4 sum83 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop328 : Stops 328 :=
  checkStep 328 302 (mulSum sum8 sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop316 : Stops 316 :=
  checkStep 316 244 (mulSum sum4 sum79 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop312 : Stops 312 :=
  checkStep 312 528 (mulSum (mulSum sum8 sum3 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop528)

private theorem stop306 : Stops 306 :=
  checkStep 306 396 (mulSum (mulSum sum2 sum9 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop396)

private theorem stop305 : Stops 305 :=
  checkStep 305 67 (mulSum sum5 sum61 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop304 : Stops 304 :=
  checkStep 304 316 (mulSum sum16 sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop316)

private theorem stop303 : Stops 303 :=
  checkStep 303 105 (mulSum sum3 sum101 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop302 : Stops 302 :=
  checkStep 302 154 (mulSum sum2 sum151 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop301 : Stops 301 :=
  checkStep 301 51 (mulSum sum7 sum43 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop300 : Stops 300 :=
  checkStep 300 568 (mulSum (mulSum sum4 sum3 rfl) sum25 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop568)

private theorem stop299 : Stops 299 :=
  checkStep 299 37 (mulSum sum13 sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop298 : Stops 298 :=
  checkStep 298 152 (mulSum sum2 sum149 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop297 : Stops 297 :=
  checkStep 297 183 (mulSum sum27 sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop296 : Stops 296 :=
  checkStep 296 274 (mulSum sum8 sum37 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop295 : Stops 295 :=
  checkStep 295 65 (mulSum sum5 sum59 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop294 : Stops 294 :=
  checkStep 294 390 (mulSum (mulSum sum2 sum3 rfl) sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop390)

private theorem stop293 : Stops 293 :=
  checkStep 293 1 sum293
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop292 : Stops 292 :=
  checkStep 292 226 (mulSum sum4 sum73 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop291 : Stops 291 :=
  checkStep 291 101 (mulSum sum3 sum97 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop290 : Stops 290 :=
  checkStep 290 250 (mulSum (mulSum sum2 sum5 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop289 : Stops 289 :=
  checkStep 289 18 sum289
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop288 : Stops 288 :=
  checkStep 288 531 (mulSum sum32 sum9 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop531)

private theorem stop287 : Stops 287 :=
  checkStep 287 49 (mulSum sum7 sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop286 : Stops 286 :=
  checkStep 286 218 (mulSum (mulSum sum2 sum11 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop285 : Stops 285 :=
  checkStep 285 195 (mulSum (mulSum sum3 sum5 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop284 : Stops 284 :=
  checkStep 284 220 (mulSum sum4 sum71 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop283 : Stops 283 :=
  checkStep 283 1 sum283
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop282 : Stops 282 :=
  checkStep 282 294 (mulSum (mulSum sum2 sum3 rfl) sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop294)

private theorem stop281 : Stops 281 :=
  checkStep 281 1 sum281
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop280 : Stops 280 :=
  checkStep 280 440 (mulSum (mulSum sum8 sum5 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop440)

private theorem stop279 : Stops 279 :=
  checkStep 279 137 (mulSum sum9 sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop278 : Stops 278 :=
  checkStep 278 142 (mulSum sum2 sum139 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop277 : Stops 277 :=
  checkStep 277 1 sum277
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop276 : Stops 276 :=
  checkStep 276 396 (mulSum (mulSum sum4 sum3 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop396)

private theorem stop275 : Stops 275 :=
  checkStep 275 97 (mulSum sum25 sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop274 : Stops 274 :=
  checkStep 274 140 (mulSum sum2 sum137 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop273 : Stops 273 :=
  checkStep 273 175 (mulSum (mulSum sum3 sum7 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop272 : Stops 272 :=
  checkStep 272 286 (mulSum sum16 sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop286)

private theorem stop271 : Stops 271 :=
  checkStep 271 1 sum271
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop270 : Stops 270 :=
  checkStep 270 450 (mulSum (mulSum sum2 sum27 rfl) sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop450)

private theorem stop269 : Stops 269 :=
  checkStep 269 1 sum269
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop268 : Stops 268 :=
  checkStep 268 208 (mulSum sum4 sum67 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop267 : Stops 267 :=
  checkStep 267 93 (mulSum sum3 sum89 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop266 : Stops 266 :=
  checkStep 266 214 (mulSum (mulSum sum2 sum7 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop265 : Stops 265 :=
  checkStep 265 59 (mulSum sum5 sum53 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop264 : Stops 264 :=
  checkStep 264 456 (mulSum (mulSum sum8 sum3 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop456)

private theorem stop263 : Stops 263 :=
  checkStep 263 1 sum263
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop262 : Stops 262 :=
  checkStep 262 134 (mulSum sum2 sum131 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop261 : Stops 261 :=
  checkStep 261 129 (mulSum sum9 sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop260 : Stops 260 :=
  checkStep 260 328 (mulSum (mulSum sum4 sum5 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop328)

private theorem stop259 : Stops 259 :=
  checkStep 259 45 (mulSum sum7 sum37 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop258 : Stops 258 :=
  checkStep 258 270 (mulSum (mulSum sum2 sum3 rfl) sum43 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop270)

private theorem stop257 : Stops 257 :=
  checkStep 257 1 sum257
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop256 : Stops 256 :=
  checkStep 256 255 sum256
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop255 : Stops 255 :=
  checkStep 255 177 (mulSum (mulSum sum3 sum5 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop254 : Stops 254 :=
  checkStep 254 130 (mulSum sum2 sum127 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop253 : Stops 253 :=
  checkStep 253 35 (mulSum sum11 sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop252 : Stops 252 :=
  checkStep 252 476 (mulSum (mulSum sum4 sum9 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop476)

private theorem stop251 : Stops 251 :=
  checkStep 251 1 sum251
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop250 : Stops 250 :=
  checkStep 250 218 (mulSum sum2 sum125 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop249 : Stops 249 :=
  checkStep 249 87 (mulSum sum3 sum83 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop248 : Stops 248 :=
  checkStep 248 232 (mulSum sum8 sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop247 : Stops 247 :=
  checkStep 247 33 (mulSum sum13 sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop246 : Stops 246 :=
  checkStep 246 258 (mulSum (mulSum sum2 sum3 rfl) sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop258)

private theorem stop245 : Stops 245 :=
  checkStep 245 97 (mulSum sum5 sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop244 : Stops 244 :=
  checkStep 244 190 (mulSum sum4 sum61 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop243 : Stops 243 :=
  checkStep 243 121 sum243
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop242 : Stops 242 :=
  checkStep 242 157 (mulSum sum2 sum121 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop241 : Stops 241 :=
  checkStep 241 1 sum241
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop240 : Stops 240 :=
  checkStep 240 504 (mulSum (mulSum sum16 sum3 rfl) sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop504)

private theorem stop239 : Stops 239 :=
  checkStep 239 1 sum239
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop238 : Stops 238 :=
  checkStep 238 194 (mulSum (mulSum sum2 sum7 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop237 : Stops 237 :=
  checkStep 237 83 (mulSum sum3 sum79 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop236 : Stops 236 :=
  checkStep 236 184 (mulSum sum4 sum59 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop235 : Stops 235 :=
  checkStep 235 53 (mulSum sum5 sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop234 : Stops 234 :=
  checkStep 234 312 (mulSum (mulSum sum2 sum9 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop312)

private theorem stop233 : Stops 233 :=
  checkStep 233 1 sum233
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop232 : Stops 232 :=
  checkStep 232 218 (mulSum sum8 sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop231 : Stops 231 :=
  checkStep 231 153 (mulSum (mulSum sum3 sum7 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop230 : Stops 230 :=
  checkStep 230 202 (mulSum (mulSum sum2 sum5 rfl) sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop229 : Stops 229 :=
  checkStep 229 1 sum229
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop228 : Stops 228 :=
  checkStep 228 332 (mulSum (mulSum sum4 sum3 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop332)

private theorem stop227 : Stops 227 :=
  checkStep 227 1 sum227
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop226 : Stops 226 :=
  checkStep 226 116 (mulSum sum2 sum113 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop225 : Stops 225 :=
  checkStep 225 178 (mulSum sum9 sum25 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop224 : Stops 224 :=
  checkStep 224 280 (mulSum sum32 sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop280)

private theorem stop223 : Stops 223 :=
  checkStep 223 1 sum223
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop222 : Stops 222 :=
  checkStep 222 234 (mulSum (mulSum sum2 sum3 rfl) sum37 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop234)

private theorem stop221 : Stops 221 :=
  checkStep 221 31 (mulSum sum13 sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop220 : Stops 220 :=
  checkStep 220 284 (mulSum (mulSum sum4 sum5 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop284)

private theorem stop219 : Stops 219 :=
  checkStep 219 77 (mulSum sum3 sum73 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop218 : Stops 218 :=
  checkStep 218 112 (mulSum sum2 sum109 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop217 : Stops 217 :=
  checkStep 217 39 (mulSum sum7 sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop216 : Stops 216 :=
  checkStep 216 384 (mulSum sum8 sum27 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop384)

private theorem stop215 : Stops 215 :=
  checkStep 215 49 (mulSum sum5 sum43 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop214 : Stops 214 :=
  checkStep 214 110 (mulSum sum2 sum107 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop213 : Stops 213 :=
  checkStep 213 75 (mulSum sum3 sum71 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop212 : Stops 212 :=
  checkStep 212 166 (mulSum sum4 sum53 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop211 : Stops 211 :=
  checkStep 211 1 sum211
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop210 : Stops 210 :=
  checkStep 210 366 (mulSum (mulSum (mulSum sum2 sum3 rfl) sum5 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop366)

private theorem stop209 : Stops 209 :=
  checkStep 209 31 (mulSum sum11 sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop208 : Stops 208 :=
  checkStep 208 226 (mulSum sum16 sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop226)

private theorem stop207 : Stops 207 :=
  checkStep 207 105 (mulSum sum9 sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop206 : Stops 206 :=
  checkStep 206 106 (mulSum sum2 sum103 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop205 : Stops 205 :=
  checkStep 205 47 (mulSum sum5 sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop204 : Stops 204 :=
  checkStep 204 300 (mulSum (mulSum sum4 sum3 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop300)

private theorem stop203 : Stops 203 :=
  checkStep 203 37 (mulSum sum7 sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop202 : Stops 202 :=
  checkStep 202 104 (mulSum sum2 sum101 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop201 : Stops 201 :=
  checkStep 201 71 (mulSum sum3 sum67 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop200 : Stops 200 :=
  checkStep 200 265 (mulSum sum8 sum25 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop265)

private theorem stop199 : Stops 199 :=
  checkStep 199 1 sum199
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop198 : Stops 198 :=
  checkStep 198 270 (mulSum (mulSum sum2 sum9 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop270)

private theorem stop197 : Stops 197 :=
  checkStep 197 1 sum197
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop196 : Stops 196 :=
  checkStep 196 203 (mulSum sum4 sum49 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop203)

private theorem stop195 : Stops 195 :=
  checkStep 195 141 (mulSum (mulSum sum3 sum5 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop194 : Stops 194 :=
  checkStep 194 100 (mulSum sum2 sum97 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop193 : Stops 193 :=
  checkStep 193 1 sum193
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop192 : Stops 192 :=
  checkStep 192 316 (mulSum sum64 sum3 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop316)

private theorem stop191 : Stops 191 :=
  checkStep 191 1 sum191
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop190 : Stops 190 :=
  checkStep 190 170 (mulSum (mulSum sum2 sum5 rfl) sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop189 : Stops 189 :=
  checkStep 189 131 (mulSum sum27 sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop188 : Stops 188 :=
  checkStep 188 148 (mulSum sum4 sum47 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop187 : Stops 187 :=
  checkStep 187 29 (mulSum sum11 sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop186 : Stops 186 :=
  checkStep 186 198 (mulSum (mulSum sum2 sum3 rfl) sum31 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop198)

private theorem stop185 : Stops 185 :=
  checkStep 185 43 (mulSum sum5 sum37 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop184 : Stops 184 :=
  checkStep 184 176 (mulSum sum8 sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop183 : Stops 183 :=
  checkStep 183 65 (mulSum sum3 sum61 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop182 : Stops 182 :=
  checkStep 182 154 (mulSum (mulSum sum2 sum7 rfl) sum13 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop181 : Stops 181 :=
  checkStep 181 1 sum181
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop180 : Stops 180 :=
  checkStep 180 366 (mulSum (mulSum sum4 sum9 rfl) sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop366)

private theorem stop179 : Stops 179 :=
  checkStep 179 1 sum179
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop178 : Stops 178 :=
  checkStep 178 92 (mulSum sum2 sum89 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop177 : Stops 177 :=
  checkStep 177 63 (mulSum sum3 sum59 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop176 : Stops 176 :=
  checkStep 176 196 (mulSum sum16 sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop196)

private theorem stop175 : Stops 175 :=
  checkStep 175 73 (mulSum sum25 sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop174 : Stops 174 :=
  checkStep 174 186 (mulSum (mulSum sum2 sum3 rfl) sum29 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop186)

private theorem stop173 : Stops 173 :=
  checkStep 173 1 sum173
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop172 : Stops 172 :=
  checkStep 172 136 (mulSum sum4 sum43 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop171 : Stops 171 :=
  checkStep 171 89 (mulSum sum9 sum19 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop170 : Stops 170 :=
  checkStep 170 154 (mulSum (mulSum sum2 sum5 rfl) sum17 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop169 : Stops 169 :=
  checkStep 169 14 sum169
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop168 : Stops 168 :=
  checkStep 168 312 (mulSum (mulSum sum8 sum3 rfl) sum7 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop312)

private theorem stop167 : Stops 167 :=
  checkStep 167 1 sum167
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop166 : Stops 166 :=
  checkStep 166 86 (mulSum sum2 sum83 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop165 : Stops 165 :=
  checkStep 165 123 (mulSum (mulSum sum3 sum5 rfl) sum11 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop164 : Stops 164 :=
  checkStep 164 130 (mulSum sum4 sum41 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop163 : Stops 163 :=
  checkStep 163 1 sum163
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop162 : Stops 162 :=
  checkStep 162 201 (mulSum sum2 sum81 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop201)

private theorem stop161 : Stops 161 :=
  checkStep 161 31 (mulSum sum7 sum23 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop160 : Stops 160 :=
  checkStep 160 218 (mulSum sum32 sum5 rfl)
    rfl rfl (by decide +kernel) (Or.inr stop218)

private theorem stop159 : Stops 159 :=
  checkStep 159 57 (mulSum sum3 sum53 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop158 : Stops 158 :=
  checkStep 158 82 (mulSum sum2 sum79 rfl)
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

private theorem stop157 : Stops 157 :=
  checkStep 157 1 sum157
    rfl rfl (by decide +kernel) (Or.inl (by decide +kernel))

/-! ## Consecutive intervals of starting values -/

private def Band (lo hi : ℕ) : Prop := ∀ n : ℕ, lo ≤ n → n ≤ hi → Stops n

private theorem extendBand {lo hi : ℕ} (h : Stops lo) (t : Band (lo + 1) hi) :
    Band lo hi := by
  intro n hn hn'
  rcases Nat.eq_or_lt_of_le hn with he | hl
  · exact he ▸ h
  · exact t n hl hn'

private theorem band306 : Band 306 306 := by
  intro n hn hn'
  exact (Nat.le_antisymm hn hn') ▸ stop306

private theorem band296 : Band 296 306 :=
  extendBand stop296 (extendBand stop297 (extendBand stop298 (extendBand stop299 (extendBand stop300 (
    extendBand stop301 (extendBand stop302 (extendBand stop303 (extendBand stop304 (extendBand stop305 band306)))))))))

private theorem band286 : Band 286 306 :=
  extendBand stop286 (extendBand stop287 (extendBand stop288 (extendBand stop289 (extendBand stop290 (
    extendBand stop291 (extendBand stop292 (extendBand stop293 (extendBand stop294 (extendBand stop295 band296)))))))))

private theorem band276 : Band 276 306 :=
  extendBand stop276 (extendBand stop277 (extendBand stop278 (extendBand stop279 (extendBand stop280 (
    extendBand stop281 (extendBand stop282 (extendBand stop283 (extendBand stop284 (extendBand stop285 band286)))))))))

private theorem band266 : Band 266 306 :=
  extendBand stop266 (extendBand stop267 (extendBand stop268 (extendBand stop269 (extendBand stop270 (
    extendBand stop271 (extendBand stop272 (extendBand stop273 (extendBand stop274 (extendBand stop275 band276)))))))))

private theorem band256 : Band 256 306 :=
  extendBand stop256 (extendBand stop257 (extendBand stop258 (extendBand stop259 (extendBand stop260 (
    extendBand stop261 (extendBand stop262 (extendBand stop263 (extendBand stop264 (extendBand stop265 band266)))))))))

private theorem band246 : Band 246 306 :=
  extendBand stop246 (extendBand stop247 (extendBand stop248 (extendBand stop249 (extendBand stop250 (
    extendBand stop251 (extendBand stop252 (extendBand stop253 (extendBand stop254 (extendBand stop255 band256)))))))))

private theorem band236 : Band 236 306 :=
  extendBand stop236 (extendBand stop237 (extendBand stop238 (extendBand stop239 (extendBand stop240 (
    extendBand stop241 (extendBand stop242 (extendBand stop243 (extendBand stop244 (extendBand stop245 band246)))))))))

private theorem band226 : Band 226 306 :=
  extendBand stop226 (extendBand stop227 (extendBand stop228 (extendBand stop229 (extendBand stop230 (
    extendBand stop231 (extendBand stop232 (extendBand stop233 (extendBand stop234 (extendBand stop235 band236)))))))))

private theorem band216 : Band 216 306 :=
  extendBand stop216 (extendBand stop217 (extendBand stop218 (extendBand stop219 (extendBand stop220 (
    extendBand stop221 (extendBand stop222 (extendBand stop223 (extendBand stop224 (extendBand stop225 band226)))))))))

private theorem band206 : Band 206 306 :=
  extendBand stop206 (extendBand stop207 (extendBand stop208 (extendBand stop209 (extendBand stop210 (
    extendBand stop211 (extendBand stop212 (extendBand stop213 (extendBand stop214 (extendBand stop215 band216)))))))))

private theorem band196 : Band 196 306 :=
  extendBand stop196 (extendBand stop197 (extendBand stop198 (extendBand stop199 (extendBand stop200 (
    extendBand stop201 (extendBand stop202 (extendBand stop203 (extendBand stop204 (extendBand stop205 band206)))))))))

private theorem band186 : Band 186 306 :=
  extendBand stop186 (extendBand stop187 (extendBand stop188 (extendBand stop189 (extendBand stop190 (
    extendBand stop191 (extendBand stop192 (extendBand stop193 (extendBand stop194 (extendBand stop195 band196)))))))))

private theorem band176 : Band 176 306 :=
  extendBand stop176 (extendBand stop177 (extendBand stop178 (extendBand stop179 (extendBand stop180 (
    extendBand stop181 (extendBand stop182 (extendBand stop183 (extendBand stop184 (extendBand stop185 band186)))))))))

private theorem band166 : Band 166 306 :=
  extendBand stop166 (extendBand stop167 (extendBand stop168 (extendBand stop169 (extendBand stop170 (
    extendBand stop171 (extendBand stop172 (extendBand stop173 (extendBand stop174 (extendBand stop175 band176)))))))))

private theorem band157 : Band 157 306 :=
  extendBand stop157 (extendBand stop158 (extendBand stop159 (extendBand stop160 (extendBand stop161 (
    extendBand stop162 (extendBand stop163 (extendBand stop164 (extendBand stop165 band166))))))))

end Aliquot157To306

theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo _ hhi grow _ _ _
  exact Aliquot157To306.band157 n hlo hhi grow
