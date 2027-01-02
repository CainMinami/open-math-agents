import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H1_R1

/-!
# A failure of strict growth for each aliquot start from 82 through 156

Lucas certificates establish primality of the factors used below. We evaluate the sum of
divisors on prime powers and multiply over coprime factors. Each orbit proof either exhibits
a nonincrease or refers to the already proved result for the next, larger number.
-/

-- Credit: @Qwert-ly

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences
open OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3

namespace AliquotBand82

-- Each round consumes one bit. All the certificates supply enough rounds to reach
-- exponent zero. The single recursive result is squared by natural exponentiation.
private def powMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % p
  | k + 1, e => ((powMod p a k (e / 2)) ^ 2 * a ^ (e % 2)) % p

private theorem castPowMod (p a k e : ℕ) :
    (powMod p a k e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing e with
  | zero => rw [powMod, ZMod.natCast_mod, Nat.cast_pow]
  | succ k ih =>
    rw [powMod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_pow,
      ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

-- Tests on the prime divisors of d, where d is a partial product for p - 1.
private def Tested (p a d : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ d → (a : ZMod p) ^ ((p - 1) / r) ≠ 1

private theorem testPower (p a k : ℕ) {q : ℕ} (hq : q.Prime) (e : ℕ)
    (hne : powMod p a k ((p - 1) / q) % p ≠ 1 % p) : Tested p a (q ^ e) := by
  intro r hr hd
  have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd)
  subst r
  intro h
  apply hne
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [castPowMod, Nat.cast_one, h]

private theorem testMul {p a x y : ℕ} (hx : Tested p a x) (hy : Tested p a y) :
    Tested p a (x * y) := by
  intro r hr hd
  exact (hr.dvd_mul.mp hd).elim (hx r hr) (hy r hr)

private theorem certify (p a k : ℕ) {d : ℕ} (hd : Tested p a d)
    (h : d = p - 1 ∧ powMod p a k (p - 1) = 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← castPowMod p a k (p - 1), h.2, Nat.cast_one]
  · rw [h.1] at hd
    exact hd

private theorem pr2 : Nat.Prime 2 := Nat.prime_two

private theorem pr3 : Nat.Prime 3 :=
  certify 3 2 2
    (testPower 3 2 2 pr2 1 (by decide +kernel))
    (by decide +kernel)

private theorem pr5 : Nat.Prime 5 :=
  certify 5 2 3
    (testPower 5 2 3 pr2 2 (by decide +kernel))
    (by decide +kernel)

private theorem pr7 : Nat.Prime 7 :=
  certify 7 3 3
    (testMul (testPower 7 3 3 pr2 1 (by decide +kernel))
      (testPower 7 3 3 pr3 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr11 : Nat.Prime 11 :=
  certify 11 2 4
    (testMul (testPower 11 2 4 pr2 1 (by decide +kernel))
      (testPower 11 2 4 pr5 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr13 : Nat.Prime 13 :=
  certify 13 2 4
    (testMul (testPower 13 2 4 pr2 2 (by decide +kernel))
      (testPower 13 2 4 pr3 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr17 : Nat.Prime 17 :=
  certify 17 3 5
    (testPower 17 3 5 pr2 4 (by decide +kernel))
    (by decide +kernel)

private theorem pr19 : Nat.Prime 19 :=
  certify 19 2 5
    (testMul (testPower 19 2 5 pr2 1 (by decide +kernel))
      (testPower 19 2 5 pr3 2 (by decide +kernel)))
    (by decide +kernel)

private theorem pr23 : Nat.Prime 23 :=
  certify 23 5 5
    (testMul (testPower 23 5 5 pr2 1 (by decide +kernel))
      (testPower 23 5 5 pr11 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr29 : Nat.Prime 29 :=
  certify 29 2 5
    (testMul (testPower 29 2 5 pr2 2 (by decide +kernel))
      (testPower 29 2 5 pr7 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr31 : Nat.Prime 31 :=
  certify 31 3 5
    (testMul (testPower 31 3 5 pr2 1 (by decide +kernel))
      (testMul (testPower 31 3 5 pr3 1 (by decide +kernel))
        (testPower 31 3 5 pr5 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr37 : Nat.Prime 37 :=
  certify 37 2 6
    (testMul (testPower 37 2 6 pr2 2 (by decide +kernel))
      (testPower 37 2 6 pr3 2 (by decide +kernel)))
    (by decide +kernel)

private theorem pr41 : Nat.Prime 41 :=
  certify 41 6 6
    (testMul (testPower 41 6 6 pr2 3 (by decide +kernel))
      (testPower 41 6 6 pr5 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr43 : Nat.Prime 43 :=
  certify 43 3 6
    (testMul (testPower 43 3 6 pr2 1 (by decide +kernel))
      (testMul (testPower 43 3 6 pr3 1 (by decide +kernel))
        (testPower 43 3 6 pr7 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr47 : Nat.Prime 47 :=
  certify 47 5 6
    (testMul (testPower 47 5 6 pr2 1 (by decide +kernel))
      (testPower 47 5 6 pr23 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr53 : Nat.Prime 53 :=
  certify 53 2 6
    (testMul (testPower 53 2 6 pr2 2 (by decide +kernel))
      (testPower 53 2 6 pr13 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr59 : Nat.Prime 59 :=
  certify 59 2 6
    (testMul (testPower 59 2 6 pr2 1 (by decide +kernel))
      (testPower 59 2 6 pr29 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr61 : Nat.Prime 61 :=
  certify 61 2 6
    (testMul (testPower 61 2 6 pr2 2 (by decide +kernel))
      (testMul (testPower 61 2 6 pr3 1 (by decide +kernel))
        (testPower 61 2 6 pr5 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr67 : Nat.Prime 67 :=
  certify 67 2 7
    (testMul (testPower 67 2 7 pr2 1 (by decide +kernel))
      (testMul (testPower 67 2 7 pr3 1 (by decide +kernel))
        (testPower 67 2 7 pr11 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr71 : Nat.Prime 71 :=
  certify 71 7 7
    (testMul (testPower 71 7 7 pr2 1 (by decide +kernel))
      (testMul (testPower 71 7 7 pr5 1 (by decide +kernel))
        (testPower 71 7 7 pr7 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr73 : Nat.Prime 73 :=
  certify 73 5 7
    (testMul (testPower 73 5 7 pr2 3 (by decide +kernel))
      (testPower 73 5 7 pr3 2 (by decide +kernel)))
    (by decide +kernel)

private theorem pr79 : Nat.Prime 79 :=
  certify 79 3 7
    (testMul (testPower 79 3 7 pr2 1 (by decide +kernel))
      (testMul (testPower 79 3 7 pr3 1 (by decide +kernel))
        (testPower 79 3 7 pr13 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr83 : Nat.Prime 83 :=
  certify 83 2 7
    (testMul (testPower 83 2 7 pr2 1 (by decide +kernel))
      (testPower 83 2 7 pr41 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr89 : Nat.Prime 89 :=
  certify 89 3 7
    (testMul (testPower 89 3 7 pr2 3 (by decide +kernel))
      (testPower 89 3 7 pr11 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr97 : Nat.Prime 97 :=
  certify 97 5 7
    (testMul (testPower 97 5 7 pr2 5 (by decide +kernel))
      (testPower 97 5 7 pr3 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr101 : Nat.Prime 101 :=
  certify 101 2 7
    (testMul (testPower 101 2 7 pr2 2 (by decide +kernel))
      (testPower 101 2 7 pr5 2 (by decide +kernel)))
    (by decide +kernel)

private theorem pr103 : Nat.Prime 103 :=
  certify 103 5 7
    (testMul (testPower 103 5 7 pr2 1 (by decide +kernel))
      (testMul (testPower 103 5 7 pr3 1 (by decide +kernel))
        (testPower 103 5 7 pr17 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr107 : Nat.Prime 107 :=
  certify 107 2 7
    (testMul (testPower 107 2 7 pr2 1 (by decide +kernel))
      (testPower 107 2 7 pr53 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr109 : Nat.Prime 109 :=
  certify 109 6 7
    (testMul (testPower 109 6 7 pr2 2 (by decide +kernel))
      (testPower 109 6 7 pr3 3 (by decide +kernel)))
    (by decide +kernel)

private theorem pr113 : Nat.Prime 113 :=
  certify 113 3 7
    (testMul (testPower 113 3 7 pr2 4 (by decide +kernel))
      (testPower 113 3 7 pr7 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr127 : Nat.Prime 127 :=
  certify 127 3 7
    (testMul (testPower 127 3 7 pr2 1 (by decide +kernel))
      (testMul (testPower 127 3 7 pr3 2 (by decide +kernel))
        (testPower 127 3 7 pr7 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr131 : Nat.Prime 131 :=
  certify 131 2 8
    (testMul (testPower 131 2 8 pr2 1 (by decide +kernel))
      (testMul (testPower 131 2 8 pr5 1 (by decide +kernel))
        (testPower 131 2 8 pr13 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr137 : Nat.Prime 137 :=
  certify 137 3 8
    (testMul (testPower 137 3 8 pr2 3 (by decide +kernel))
      (testPower 137 3 8 pr17 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr139 : Nat.Prime 139 :=
  certify 139 2 8
    (testMul (testPower 139 2 8 pr2 1 (by decide +kernel))
      (testMul (testPower 139 2 8 pr3 1 (by decide +kernel))
        (testPower 139 2 8 pr23 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr149 : Nat.Prime 149 :=
  certify 149 2 8
    (testMul (testPower 149 2 8 pr2 2 (by decide +kernel))
      (testPower 149 2 8 pr37 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr151 : Nat.Prime 151 :=
  certify 151 6 8
    (testMul (testPower 151 6 8 pr2 1 (by decide +kernel))
      (testMul (testPower 151 6 8 pr3 1 (by decide +kernel))
        (testPower 151 6 8 pr5 2 (by decide +kernel))))
    (by decide +kernel)

private theorem pr199 : Nat.Prime 199 :=
  certify 199 3 8
    (testMul (testPower 199 3 8 pr2 1 (by decide +kernel))
      (testMul (testPower 199 3 8 pr3 2 (by decide +kernel))
        (testPower 199 3 8 pr11 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr277 : Nat.Prime 277 :=
  certify 277 5 9
    (testMul (testPower 277 5 9 pr2 2 (by decide +kernel))
      (testMul (testPower 277 5 9 pr3 1 (by decide +kernel))
        (testPower 277 5 9 pr23 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr293 : Nat.Prime 293 :=
  certify 293 2 9
    (testMul (testPower 293 2 9 pr2 2 (by decide +kernel))
      (testPower 293 2 9 pr73 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr311 : Nat.Prime 311 :=
  certify 311 17 9
    (testMul (testPower 311 17 9 pr2 1 (by decide +kernel))
      (testMul (testPower 311 17 9 pr5 1 (by decide +kernel))
        (testPower 311 17 9 pr31 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr461 : Nat.Prime 461 :=
  certify 461 2 9
    (testMul (testPower 461 2 9 pr2 2 (by decide +kernel))
      (testMul (testPower 461 2 9 pr5 1 (by decide +kernel))
        (testPower 461 2 9 pr23 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr557 : Nat.Prime 557 :=
  certify 557 2 10
    (testMul (testPower 557 2 10 pr2 2 (by decide +kernel))
      (testPower 557 2 10 pr139 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr947 : Nat.Prime 947 :=
  certify 947 2 10
    (testMul (testPower 947 2 10 pr2 1 (by decide +kernel))
      (testMul (testPower 947 2 10 pr11 1 (by decide +kernel))
        (testPower 947 2 10 pr43 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr1009 : Nat.Prime 1009 :=
  certify 1009 11 10
    (testMul (testPower 1009 11 10 pr2 4 (by decide +kernel))
      (testMul (testPower 1009 11 10 pr3 2 (by decide +kernel))
        (testPower 1009 11 10 pr7 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr1171 : Nat.Prime 1171 :=
  certify 1171 2 11
    (testMul (testPower 1171 2 11 pr2 1 (by decide +kernel))
      (testMul (testPower 1171 2 11 pr3 2 (by decide +kernel))
        (testMul (testPower 1171 2 11 pr5 1 (by decide +kernel))
          (testPower 1171 2 11 pr13 1 (by decide +kernel)))))
    (by decide +kernel)

private theorem pr1361 : Nat.Prime 1361 :=
  certify 1361 3 11
    (testMul (testPower 1361 3 11 pr2 4 (by decide +kernel))
      (testMul (testPower 1361 3 11 pr5 1 (by decide +kernel))
        (testPower 1361 3 11 pr17 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr3121 : Nat.Prime 3121 :=
  certify 3121 7 12
    (testMul (testPower 3121 7 12 pr2 4 (by decide +kernel))
      (testMul (testPower 3121 7 12 pr3 1 (by decide +kernel))
        (testMul (testPower 3121 7 12 pr5 1 (by decide +kernel))
          (testPower 3121 7 12 pr13 1 (by decide +kernel)))))
    (by decide +kernel)

private theorem pr4457 : Nat.Prime 4457 :=
  certify 4457 3 13
    (testMul (testPower 4457 3 13 pr2 3 (by decide +kernel))
      (testPower 4457 3 13 pr557 1 (by decide +kernel)))
    (by decide +kernel)

private theorem pr14081 : Nat.Prime 14081 :=
  certify 14081 3 14
    (testMul (testPower 14081 3 14 pr2 8 (by decide +kernel))
      (testMul (testPower 14081 3 14 pr5 1 (by decide +kernel))
        (testPower 14081 3 14 pr11 1 (by decide +kernel))))
    (by decide +kernel)

private theorem pr122299 : Nat.Prime 122299 :=
  certify 122299 2 17
    (testMul (testPower 122299 2 17 pr2 1 (by decide +kernel))
      (testMul (testPower 122299 2 17 pr3 1 (by decide +kernel))
        (testMul (testPower 122299 2 17 pr11 1 (by decide +kernel))
          (testMul (testPower 122299 2 17 pr17 1 (by decide +kernel))
            (testPower 122299 2 17 pr109 1 (by decide +kernel))))))
    (by decide +kernel)

-- Keep both the argument and the sum as indices, so the kernel need only evaluate
-- products, powers, quotients and gcds of natural numbers.
private def SumCert (n s : ℕ) : Prop := (∑ d ∈ n.divisors, d) = s

private theorem primeBlock {p : ℕ} (hp : p.Prime) (e : ℕ) :
    SumCert (p ^ e) ((p ^ (e + 1) - 1) / (p - 1)) := by
  unfold SumCert
  rw [sum_divisors_prime_pow hp, ← geom_sum_prime_pow hp.one_le e,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

private theorem combineSums {x s y t : ℕ} (hx : SumCert x s) (hy : SumCert y t)
    (hc : Nat.gcd x y = 1) : SumCert (x * y) (s * t) := by
  unfold SumCert at hx hy ⊢
  rw [sum_divisors_mul_of_coprime (Nat.coprime_iff_gcd_eq_one.mpr hc), hx, hy]

private theorem stepEq {n b x s : ℕ} (hs : SumCert x s)
    (h : x = n ∧ s = b + n ∧ 0 < n) : aliquot n = b := by
  rw [h.1, h.2.1] at hs
  exact Nat.add_right_cancel ((aliquot_add_self h.2.2).trans hs)

private def Stops (n : ℕ) : Prop :=
  (∀ t : ℕ, aliquot^[t] n < aliquot^[t + 1] n) → False

private theorem stopHere (n b : ℕ) {x s : ℕ} (hs : SumCert x s)
    (h : x = n ∧ s = b + n ∧ 0 < n ∧ b ≤ n) : Stops n := by
  intro hinc
  have he : aliquot n = b := stepEq hs ⟨h.1, h.2.1, h.2.2.1⟩
  have hlt : n < aliquot n := hinc 0
  rw [he] at hlt
  exact Nat.not_lt_of_ge h.2.2.2 hlt

private theorem stopBefore (n b : ℕ) (hb : Stops b) {x s : ℕ} (hs : SumCert x s)
    (h : x = n ∧ s = b + n ∧ 0 < n) : Stops n := by
  intro hinc
  have he : aliquot n = b := stepEq hs h
  rw [← he] at hb
  exact hb (fun t => hinc (t + 1))

-- Work in descending order so each increasing edge refers to an earlier theorem.

private theorem stop2109796 : Stops 2109796 :=
  stopHere 2109796 1889486
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr13 2)
        (primeBlock pr3121 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop1956812 : Stops 1956812 :=
  stopBefore 1956812 2109796 stop2109796
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr11 2)
        (combineSums (primeBlock pr13 1)
          (primeBlock pr311 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop1467588 : Stops 1467588 :=
  stopBefore 1467588 1956812 stop1956812
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr122299 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop1077612 : Stops 1077612 :=
  stopBefore 1077612 1467588 stop1467588
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr89 1)
          (primeBlock pr1009 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop647748 : Stops 647748 :=
  stopBefore 647748 1077612 stop1077612
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr19 1)
          (primeBlock pr947 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop295740 : Stops 295740 :=
  stopBefore 295740 647748 stop647748
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr5 1)
          (combineSums (primeBlock pr31 1)
            (primeBlock pr53 1)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop253458 : Stops 253458 :=
  stopBefore 253458 295740 stop295740
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr14081 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop171486 : Stops 171486 :=
  stopBefore 171486 253458 stop253458
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr7 1)
          (primeBlock pr1361 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop110754 : Stops 110754 :=
  stopBefore 110754 171486 stop171486
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 3)
        (combineSums (primeBlock pr7 1)
          (primeBlock pr293 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop77406 : Stops 77406 :=
  stopBefore 77406 110754 stop110754
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr7 1)
          (combineSums (primeBlock pr19 1)
            (primeBlock pr97 1)
            (by decide +kernel))
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop63234 : Stops 63234 :=
  stopBefore 63234 77406 stop77406
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 3)
        (primeBlock pr1171 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop40446 : Stops 40446 :=
  stopBefore 40446 63234 stop63234
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 3)
        (combineSums (primeBlock pr7 1)
          (primeBlock pr107 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop32571 : Stops 32571 :=
  stopHere 32571 27333
    (combineSums (primeBlock pr3 2)
      (combineSums (primeBlock pr7 1)
        (combineSums (primeBlock pr11 1)
          (primeBlock pr47 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop26754 : Stops 26754 :=
  stopBefore 26754 40446 stop40446
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr7 3)
          (primeBlock pr13 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop26742 : Stops 26742 :=
  stopBefore 26742 26754 stop26754
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr4457 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop25098 : Stops 25098 :=
  stopBefore 25098 26742 stop26742
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr47 1)
          (primeBlock pr89 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop21606 : Stops 21606 :=
  stopBefore 21606 25098 stop25098
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr13 1)
          (primeBlock pr277 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop20886 : Stops 20886 :=
  stopBefore 20886 21606 stop21606
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr59 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop19434 : Stops 19434 :=
  stopBefore 19434 20886 stop20886
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr41 1)
          (primeBlock pr79 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop14112 : Stops 14112 :=
  stopBefore 14112 32571 stop32571
    (combineSums (primeBlock pr2 5)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr7 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop13830 : Stops 13830 :=
  stopBefore 13830 19434 stop19434
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (combineSums (primeBlock pr5 1)
          (primeBlock pr461 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop13254 : Stops 13254 :=
  stopBefore 13254 13830 stop13830
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr47 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop10746 : Stops 10746 :=
  stopBefore 10746 13254 stop13254
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 3)
        (primeBlock pr199 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop7650 : Stops 7650 :=
  stopBefore 7650 14112 stop14112
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr5 2)
          (primeBlock pr17 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop6570 : Stops 6570 :=
  stopBefore 6570 10746 stop10746
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr5 1)
          (primeBlock pr73 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop5598 : Stops 5598 :=
  stopBefore 5598 6570 stop6570
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr311 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop3762 : Stops 3762 :=
  stopBefore 3762 5598 stop5598
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (combineSums (primeBlock pr11 1)
          (primeBlock pr19 1)
          (by decide +kernel))
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop3240 : Stops 3240 :=
  stopBefore 3240 7650 stop7650
    (combineSums (primeBlock pr2 3)
      (combineSums (primeBlock pr3 4)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop2088 : Stops 2088 :=
  stopBefore 2088 3762 stop3762
    (combineSums (primeBlock pr2 3)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr29 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop1968 : Stops 1968 :=
  stopBefore 1968 3240 stop3240
    (combineSums (primeBlock pr2 4)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr41 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop1056 : Stops 1056 :=
  stopBefore 1056 1968 stop1968
    (combineSums (primeBlock pr2 5)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop960 : Stops 960 :=
  stopBefore 960 2088 stop2088
    (combineSums (primeBlock pr2 6)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop759 : Stops 759 :=
  stopHere 759 393
    (combineSums (primeBlock pr3 1)
      (combineSums (primeBlock pr11 1)
        (primeBlock pr23 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop568 : Stops 568 :=
  stopHere 568 512
    (combineSums (primeBlock pr2 3)
      (primeBlock pr71 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop528 : Stops 528 :=
  stopBefore 528 960 stop960
    (combineSums (primeBlock pr2 4)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop504 : Stops 504 :=
  stopBefore 504 1056 stop1056
    (combineSums (primeBlock pr2 3)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr7 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop450 : Stops 450 :=
  stopBefore 450 759 stop759
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr5 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop312 : Stops 312 :=
  stopBefore 312 528 stop528
    (combineSums (primeBlock pr2 3)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr13 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop300 : Stops 300 :=
  stopBefore 300 568 stop568
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr5 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop270 : Stops 270 :=
  stopBefore 270 450 stop450
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 3)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop259 : Stops 259 :=
  stopHere 259 45
    (combineSums (primeBlock pr7 1)
      (primeBlock pr37 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop240 : Stops 240 :=
  stopBefore 240 504 stop504
    (combineSums (primeBlock pr2 4)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop236 : Stops 236 :=
  stopHere 236 184
    (combineSums (primeBlock pr2 2)
      (primeBlock pr59 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop234 : Stops 234 :=
  stopBefore 234 312 stop312
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr13 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop222 : Stops 222 :=
  stopBefore 222 234 stop234
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr37 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop204 : Stops 204 :=
  stopBefore 204 300 stop300
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr17 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop203 : Stops 203 :=
  stopHere 203 37
    (combineSums (primeBlock pr7 1)
      (primeBlock pr29 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop198 : Stops 198 :=
  stopBefore 198 270 stop270
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop196 : Stops 196 :=
  stopBefore 196 203 stop203
    (combineSums (primeBlock pr2 2)
      (primeBlock pr7 2)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop186 : Stops 186 :=
  stopBefore 186 198 stop198
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr31 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop172 : Stops 172 :=
  stopHere 172 136
    (combineSums (primeBlock pr2 2)
      (primeBlock pr43 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop156 : Stops 156 :=
  stopBefore 156 236 stop236
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr13 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop155 : Stops 155 :=
  stopHere 155 37
    (combineSums (primeBlock pr5 1)
      (primeBlock pr31 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop154 : Stops 154 :=
  stopHere 154 134
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr7 1)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop153 : Stops 153 :=
  stopHere 153 81
    (combineSums (primeBlock pr3 2)
      (primeBlock pr17 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop152 : Stops 152 :=
  stopHere 152 148
    (combineSums (primeBlock pr2 3)
      (primeBlock pr19 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop151 : Stops 151 :=
  stopHere 151 1
    (primeBlock pr151 1)
    (by decide +kernel)

private theorem stop150 : Stops 150 :=
  stopBefore 150 222 stop222
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr5 2)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop149 : Stops 149 :=
  stopHere 149 1
    (primeBlock pr149 1)
    (by decide +kernel)

private theorem stop148 : Stops 148 :=
  stopHere 148 118
    (combineSums (primeBlock pr2 2)
      (primeBlock pr37 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop147 : Stops 147 :=
  stopHere 147 81
    (combineSums (primeBlock pr3 1)
      (primeBlock pr7 2)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop146 : Stops 146 :=
  stopHere 146 76
    (combineSums (primeBlock pr2 1)
      (primeBlock pr73 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop145 : Stops 145 :=
  stopHere 145 35
    (combineSums (primeBlock pr5 1)
      (primeBlock pr29 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop144 : Stops 144 :=
  stopBefore 144 259 stop259
    (combineSums (primeBlock pr2 4)
      (primeBlock pr3 2)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop143 : Stops 143 :=
  stopHere 143 25
    (combineSums (primeBlock pr11 1)
      (primeBlock pr13 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop142 : Stops 142 :=
  stopHere 142 74
    (combineSums (primeBlock pr2 1)
      (primeBlock pr71 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop141 : Stops 141 :=
  stopHere 141 51
    (combineSums (primeBlock pr3 1)
      (primeBlock pr47 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop140 : Stops 140 :=
  stopBefore 140 196 stop196
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr5 1)
        (primeBlock pr7 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop139 : Stops 139 :=
  stopHere 139 1
    (primeBlock pr139 1)
    (by decide +kernel)

private theorem stop138 : Stops 138 :=
  stopBefore 138 150 stop150
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr23 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop137 : Stops 137 :=
  stopHere 137 1
    (primeBlock pr137 1)
    (by decide +kernel)

private theorem stop136 : Stops 136 :=
  stopHere 136 134
    (combineSums (primeBlock pr2 3)
      (primeBlock pr17 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop135 : Stops 135 :=
  stopHere 135 105
    (combineSums (primeBlock pr3 3)
      (primeBlock pr5 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop134 : Stops 134 :=
  stopHere 134 70
    (combineSums (primeBlock pr2 1)
      (primeBlock pr67 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop133 : Stops 133 :=
  stopHere 133 27
    (combineSums (primeBlock pr7 1)
      (primeBlock pr19 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop132 : Stops 132 :=
  stopBefore 132 204 stop204
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop131 : Stops 131 :=
  stopHere 131 1
    (primeBlock pr131 1)
    (by decide +kernel)

private theorem stop130 : Stops 130 :=
  stopHere 130 122
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr5 1)
        (primeBlock pr13 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop129 : Stops 129 :=
  stopHere 129 47
    (combineSums (primeBlock pr3 1)
      (primeBlock pr43 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop128 : Stops 128 :=
  stopHere 128 127
    (primeBlock pr2 7)
    (by decide +kernel)

private theorem stop127 : Stops 127 :=
  stopHere 127 1
    (primeBlock pr127 1)
    (by decide +kernel)

private theorem stop126 : Stops 126 :=
  stopBefore 126 186 stop186
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr7 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop125 : Stops 125 :=
  stopHere 125 31
    (primeBlock pr5 3)
    (by decide +kernel)

private theorem stop124 : Stops 124 :=
  stopHere 124 100
    (combineSums (primeBlock pr2 2)
      (primeBlock pr31 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop123 : Stops 123 :=
  stopHere 123 45
    (combineSums (primeBlock pr3 1)
      (primeBlock pr41 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop122 : Stops 122 :=
  stopHere 122 64
    (combineSums (primeBlock pr2 1)
      (primeBlock pr61 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop121 : Stops 121 :=
  stopHere 121 12
    (primeBlock pr11 2)
    (by decide +kernel)

private theorem stop120 : Stops 120 :=
  stopBefore 120 240 stop240
    (combineSums (primeBlock pr2 3)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop119 : Stops 119 :=
  stopHere 119 25
    (combineSums (primeBlock pr7 1)
      (primeBlock pr17 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop118 : Stops 118 :=
  stopHere 118 62
    (combineSums (primeBlock pr2 1)
      (primeBlock pr59 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop117 : Stops 117 :=
  stopHere 117 65
    (combineSums (primeBlock pr3 2)
      (primeBlock pr13 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop116 : Stops 116 :=
  stopHere 116 94
    (combineSums (primeBlock pr2 2)
      (primeBlock pr29 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop115 : Stops 115 :=
  stopHere 115 29
    (combineSums (primeBlock pr5 1)
      (primeBlock pr23 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop114 : Stops 114 :=
  stopBefore 114 126 stop126
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr19 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop113 : Stops 113 :=
  stopHere 113 1
    (primeBlock pr113 1)
    (by decide +kernel)

private theorem stop112 : Stops 112 :=
  stopBefore 112 136 stop136
    (combineSums (primeBlock pr2 4)
      (primeBlock pr7 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop111 : Stops 111 :=
  stopHere 111 41
    (combineSums (primeBlock pr3 1)
      (primeBlock pr37 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop110 : Stops 110 :=
  stopHere 110 106
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr5 1)
        (primeBlock pr11 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop109 : Stops 109 :=
  stopHere 109 1
    (primeBlock pr109 1)
    (by decide +kernel)

private theorem stop108 : Stops 108 :=
  stopBefore 108 172 stop172
    (combineSums (primeBlock pr2 2)
      (primeBlock pr3 3)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop107 : Stops 107 :=
  stopHere 107 1
    (primeBlock pr107 1)
    (by decide +kernel)

private theorem stop106 : Stops 106 :=
  stopHere 106 56
    (combineSums (primeBlock pr2 1)
      (primeBlock pr53 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop105 : Stops 105 :=
  stopHere 105 87
    (combineSums (primeBlock pr3 1)
      (combineSums (primeBlock pr5 1)
        (primeBlock pr7 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop104 : Stops 104 :=
  stopBefore 104 106 stop106
    (combineSums (primeBlock pr2 3)
      (primeBlock pr13 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop103 : Stops 103 :=
  stopHere 103 1
    (primeBlock pr103 1)
    (by decide +kernel)

private theorem stop102 : Stops 102 :=
  stopBefore 102 114 stop114
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr17 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop101 : Stops 101 :=
  stopHere 101 1
    (primeBlock pr101 1)
    (by decide +kernel)

private theorem stop100 : Stops 100 :=
  stopBefore 100 117 stop117
    (combineSums (primeBlock pr2 2)
      (primeBlock pr5 2)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop99 : Stops 99 :=
  stopHere 99 57
    (combineSums (primeBlock pr3 2)
      (primeBlock pr11 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop98 : Stops 98 :=
  stopHere 98 73
    (combineSums (primeBlock pr2 1)
      (primeBlock pr7 2)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop97 : Stops 97 :=
  stopHere 97 1
    (primeBlock pr97 1)
    (by decide +kernel)

private theorem stop96 : Stops 96 :=
  stopBefore 96 156 stop156
    (combineSums (primeBlock pr2 5)
      (primeBlock pr3 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop95 : Stops 95 :=
  stopHere 95 25
    (combineSums (primeBlock pr5 1)
      (primeBlock pr19 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop94 : Stops 94 :=
  stopHere 94 50
    (combineSums (primeBlock pr2 1)
      (primeBlock pr47 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop93 : Stops 93 :=
  stopHere 93 35
    (combineSums (primeBlock pr3 1)
      (primeBlock pr31 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop92 : Stops 92 :=
  stopHere 92 76
    (combineSums (primeBlock pr2 2)
      (primeBlock pr23 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop91 : Stops 91 :=
  stopHere 91 21
    (combineSums (primeBlock pr7 1)
      (primeBlock pr13 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop90 : Stops 90 :=
  stopBefore 90 144 stop144
    (combineSums (primeBlock pr2 1)
      (combineSums (primeBlock pr3 2)
        (primeBlock pr5 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop89 : Stops 89 :=
  stopHere 89 1
    (primeBlock pr89 1)
    (by decide +kernel)

private theorem stop88 : Stops 88 :=
  stopBefore 88 92 stop92
    (combineSums (primeBlock pr2 3)
      (primeBlock pr11 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop87 : Stops 87 :=
  stopHere 87 33
    (combineSums (primeBlock pr3 1)
      (primeBlock pr29 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop86 : Stops 86 :=
  stopHere 86 46
    (combineSums (primeBlock pr2 1)
      (primeBlock pr43 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop85 : Stops 85 :=
  stopHere 85 23
    (combineSums (primeBlock pr5 1)
      (primeBlock pr17 1)
      (by decide +kernel))
    (by decide +kernel)

private theorem stop84 : Stops 84 :=
  stopBefore 84 140 stop140
    (combineSums (primeBlock pr2 2)
      (combineSums (primeBlock pr3 1)
        (primeBlock pr7 1)
        (by decide +kernel))
      (by decide +kernel))
    (by decide +kernel)

private theorem stop83 : Stops 83 :=
  stopHere 83 1
    (primeBlock pr83 1)
    (by decide +kernel)

private theorem stop82 : Stops 82 :=
  stopHere 82 44
    (combineSums (primeBlock pr2 1)
      (primeBlock pr41 1)
      (by decide +kernel))
    (by decide +kernel)

-- Inclusive intervals, extended one start at a time from the lower end.
private def Band (lo hi : ℕ) : Prop := ∀ n : ℕ, lo ≤ n → n ≤ hi → Stops n

private theorem singletonBand {n : ℕ} (h : Stops n) : Band n n := by
  intro m hlo hhi
  exact (Nat.le_antisymm hlo hhi) ▸ h

private theorem prependStart {lo hi : ℕ} (hfirst : Stops lo) (rest : Band (lo + 1) hi) :
    Band lo hi := by
  intro n hlo hhi
  rcases eq_or_lt_of_le hlo with he | ht
  · exact he ▸ hfirst
  · exact rest n ht hhi

private theorem band147 : Band 147 156 :=
  prependStart stop147
    (prependStart stop148
      (prependStart stop149
        (prependStart stop150
          (prependStart stop151
            (prependStart stop152
              (prependStart stop153
                (prependStart stop154
                  (prependStart stop155
                    (singletonBand stop156)))))))))

private theorem band137 : Band 137 156 :=
  prependStart stop137
    (prependStart stop138
      (prependStart stop139
        (prependStart stop140
          (prependStart stop141
            (prependStart stop142
              (prependStart stop143
                (prependStart stop144
                  (prependStart stop145
                    (prependStart stop146 band147)))))))))

private theorem band127 : Band 127 156 :=
  prependStart stop127
    (prependStart stop128
      (prependStart stop129
        (prependStart stop130
          (prependStart stop131
            (prependStart stop132
              (prependStart stop133
                (prependStart stop134
                  (prependStart stop135
                    (prependStart stop136 band137)))))))))

private theorem band117 : Band 117 156 :=
  prependStart stop117
    (prependStart stop118
      (prependStart stop119
        (prependStart stop120
          (prependStart stop121
            (prependStart stop122
              (prependStart stop123
                (prependStart stop124
                  (prependStart stop125
                    (prependStart stop126 band127)))))))))

private theorem band107 : Band 107 156 :=
  prependStart stop107
    (prependStart stop108
      (prependStart stop109
        (prependStart stop110
          (prependStart stop111
            (prependStart stop112
              (prependStart stop113
                (prependStart stop114
                  (prependStart stop115
                    (prependStart stop116 band117)))))))))

private theorem band97 : Band 97 156 :=
  prependStart stop97
    (prependStart stop98
      (prependStart stop99
        (prependStart stop100
          (prependStart stop101
            (prependStart stop102
              (prependStart stop103
                (prependStart stop104
                  (prependStart stop105
                    (prependStart stop106 band107)))))))))

private theorem band87 : Band 87 156 :=
  prependStart stop87
    (prependStart stop88
      (prependStart stop89
        (prependStart stop90
          (prependStart stop91
            (prependStart stop92
              (prependStart stop93
                (prependStart stop94
                  (prependStart stop95
                    (prependStart stop96 band97)))))))))

private theorem band82 : Band 82 156 :=
  prependStart stop82
    (prependStart stop83
      (prependStart stop84
        (prependStart stop85
          (prependStart stop86 band87))))

end AliquotBand82

open AliquotBand82

theorem OMA.solution : OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi hinc _ _ _
  exact band82 n hlo hhi hinc
