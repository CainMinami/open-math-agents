import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# One-prime exchanges on the multiples of `56973301988652` (Carmichael, Klee)

Write `n0 = 56973301988652 = 2^2 * 3^3 * 7^2 * 19^2 * 43^2 * 127^2`. For a prime `q` not dividing `n0`
with `q - 1 ∣ n0`, where every prime factor of `q - 1` divides `(n0 * k) / (q - 1)`, the exchange
`CarmichaelExchange.forced_square` gives `n0 * k` a second totient preimage unless `q ^ 2 ∣ k`.

* Eight primes (2287, 4903, 5419, 14479, 98299, 101347, 304039, 688087) work for every `k`.
* Nineteen more (5, 13, 29, 37, 173, 229, 509, 1549, 1597, 3557, 3613, 4789, 10837, 22877, 86869,
  152909, 196597, 202693, 1376173) work when `k` is even, since then `2` divides the cofactor.

So the step is proved here except when `k` is odd and divisible by the eight squares (`H1`), or `k`
is even and divisible by all twenty-seven squares (`H2`). Both remainders are again Carmichael's
conjecture on a set of multiples; this is the classical descent, it does not close the problem.
Prepared with Claude Code.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → ¬ 2 ∣ j →
    ∃ m : ℕ, m ≠ 56973301988652 * (2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * j) ∧
      m.totient = (56973301988652 * (2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * j)).totient

def H2 : Prop :=
  ∀ j : ℕ, 0 < j →
    ∃ m : ℕ, m ≠ 56973301988652 * (2 * (2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 * 202693 ^ 2 * 1376173 ^ 2) * j) ∧
      m.totient = (56973301988652 * (2 * (2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 * 202693 ^ 2 * 1376173 ^ 2) * j)).totient

/-- One exchange: a prime `q` with `q - 1 = e`, `e * c = n0` and every prime of `e` dividing `c * k`. -/
theorem exchange {k q e c s : ℕ} (hk : 0 < k) (hq : q.Prime) (he : q - 1 = e)
    (hec : e * c = 56973301988652) (hs : e ∣ s ^ 2) (hsd : s ∣ c * k)
    (hcop : Nat.Coprime (q ^ 2) 56973301988652) :
    (∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient) ∨ q ^ 2 ∣ k := by
  have hN : 56973301988652 * k = e * (c * k) := by rw [← mul_assoc, hec]
  have hpos : 0 < e * (c * k) := by rw [← hN]; exact Nat.mul_pos (by norm_num) hk
  rcases CarmichaelExchange.forced_square (n := e * (c * k)) (d := 1) (e := e) (r := c * k) (p := q)
      hpos hq (by simp) (Nat.coprime_one_left _)
      (fun p hp hpe => dvd_trans (hp.dvd_of_dvd_pow (dvd_trans hpe hs)) hsd)
      (by rw [totient_one, mul_one, he])
      (fun p hp hpq => by rw [he] at hpq; exact dvd_mul_of_dvd_left hpq _) with h | h
  · left
    rw [hN]
    exact h
  · right
    rw [← hN] at h
    exact hcop.dvd_of_dvd_mul_left h

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2' k hk _
  have hk0 : 0 < k := by omega
  rcases exchange (q := 2287) (e := 2286) (c := 24922704282) (s := 24922704282) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 24922704282 k) (by norm_num) with h | d0
  · exact h
  rcases exchange (q := 4903) (e := 4902) (c := 11622460626) (s := 11622460626) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 11622460626 k) (by norm_num) with h | d1
  · exact h
  rcases exchange (q := 5419) (e := 5418) (c := 10515559614) (s := 10515559614) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 10515559614 k) (by norm_num) with h | d2
  · exact h
  rcases exchange (q := 14479) (e := 14478) (c := 3935163834) (s := 3935163834) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 3935163834 k) (by norm_num) with h | d3
  · exact h
  rcases exchange (q := 98299) (e := 98298) (c := 579597774) (s := 579597774) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 579597774 k) (by norm_num) with h | d4
  · exact h
  rcases exchange (q := 101347) (e := 101346) (c := 562166262) (s := 562166262) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 562166262 k) (by norm_num) with h | d5
  · exact h
  rcases exchange (q := 304039) (e := 304038) (c := 187388754) (s := 187388754) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 187388754 k) (by norm_num) with h | d6
  · exact h
  rcases exchange (q := 688087) (e := 688086) (c := 82799682) (s := 82799682) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (dvd_mul_right 82799682 k) (by norm_num) with h | d7
  · exact h
  have a0 : 2287 ^ 2 ∣ k := d0
  have a1 : 2287 ^ 2 * 4903 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a0 d1
  have a2 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a1 d2
  have a3 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a2 d3
  have a4 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a3 d4
  have a5 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a4 d5
  have a6 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a5 d6
  have a7 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a6 d7
  by_cases h2 : 2 ∣ k
  swap
  · obtain ⟨j, rfl⟩ := a7
    have hj : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · simp [h0] at hk0
      · exact h0
    exact h1 j hj (fun hj2 => h2 (Dvd.dvd.mul_left hj2 _))
  rcases exchange (q := 5) (e := 4) (c := 14243325497163) (s := (2 * 14243325497163)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 14243325497163]; exact Nat.mul_dvd_mul_left 14243325497163 h2) (by norm_num) with h | d8
  · exact h
  rcases exchange (q := 13) (e := 12) (c := 4747775165721) (s := (2 * 4747775165721)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 4747775165721]; exact Nat.mul_dvd_mul_left 4747775165721 h2) (by norm_num) with h | d9
  · exact h
  rcases exchange (q := 29) (e := 28) (c := 2034760785309) (s := (2 * 2034760785309)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 2034760785309]; exact Nat.mul_dvd_mul_left 2034760785309 h2) (by norm_num) with h | d10
  · exact h
  rcases exchange (q := 37) (e := 36) (c := 1582591721907) (s := (2 * 1582591721907)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 1582591721907]; exact Nat.mul_dvd_mul_left 1582591721907 h2) (by norm_num) with h | d11
  · exact h
  rcases exchange (q := 173) (e := 172) (c := 331240127841) (s := (2 * 331240127841)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 331240127841]; exact Nat.mul_dvd_mul_left 331240127841 h2) (by norm_num) with h | d12
  · exact h
  rcases exchange (q := 229) (e := 228) (c := 249882903459) (s := (2 * 249882903459)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 249882903459]; exact Nat.mul_dvd_mul_left 249882903459 h2) (by norm_num) with h | d13
  · exact h
  rcases exchange (q := 509) (e := 508) (c := 112152169269) (s := (2 * 112152169269)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 112152169269]; exact Nat.mul_dvd_mul_left 112152169269 h2) (by norm_num) with h | d14
  · exact h
  rcases exchange (q := 1549) (e := 1548) (c := 36804458649) (s := (2 * 36804458649)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 36804458649]; exact Nat.mul_dvd_mul_left 36804458649 h2) (by norm_num) with h | d15
  · exact h
  rcases exchange (q := 1597) (e := 1596) (c := 35697557637) (s := (2 * 35697557637)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 35697557637]; exact Nat.mul_dvd_mul_left 35697557637 h2) (by norm_num) with h | d16
  · exact h
  rcases exchange (q := 3557) (e := 3556) (c := 16021738467) (s := (2 * 16021738467)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 16021738467]; exact Nat.mul_dvd_mul_left 16021738467 h2) (by norm_num) with h | d17
  · exact h
  rcases exchange (q := 3613) (e := 3612) (c := 15773339421) (s := (2 * 15773339421)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 15773339421]; exact Nat.mul_dvd_mul_left 15773339421 h2) (by norm_num) with h | d18
  · exact h
  rcases exchange (q := 4789) (e := 4788) (c := 11899185879) (s := (2 * 11899185879)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 11899185879]; exact Nat.mul_dvd_mul_left 11899185879 h2) (by norm_num) with h | d19
  · exact h
  rcases exchange (q := 10837) (e := 10836) (c := 5257779807) (s := (2 * 5257779807)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 5257779807]; exact Nat.mul_dvd_mul_left 5257779807 h2) (by norm_num) with h | d20
  · exact h
  rcases exchange (q := 22877) (e := 22876) (c := 2490527277) (s := (2 * 2490527277)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 2490527277]; exact Nat.mul_dvd_mul_left 2490527277 h2) (by norm_num) with h | d21
  · exact h
  rcases exchange (q := 86869) (e := 86868) (c := 655860639) (s := (2 * 655860639)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 655860639]; exact Nat.mul_dvd_mul_left 655860639 h2) (by norm_num) with h | d22
  · exact h
  rcases exchange (q := 152909) (e := 152908) (c := 372598569) (s := (2 * 372598569)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 372598569]; exact Nat.mul_dvd_mul_left 372598569 h2) (by norm_num) with h | d23
  · exact h
  rcases exchange (q := 196597) (e := 196596) (c := 289798887) (s := (2 * 289798887)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 289798887]; exact Nat.mul_dvd_mul_left 289798887 h2) (by norm_num) with h | d24
  · exact h
  rcases exchange (q := 202693) (e := 202692) (c := 281083131) (s := (2 * 281083131)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 281083131]; exact Nat.mul_dvd_mul_left 281083131 h2) (by norm_num) with h | d25
  · exact h
  rcases exchange (q := 1376173) (e := 1376172) (c := 41399841) (s := (2 * 41399841)) hk0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [mul_comm 2 41399841]; exact Nat.mul_dvd_mul_left 41399841 h2) (by norm_num) with h | d26
  · exact h
  have a8 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a7 d8
  have a9 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a8 d9
  have a10 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a9 d10
  have a11 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a10 d11
  have a12 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a11 d12
  have a13 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a12 d13
  have a14 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a13 d14
  have a15 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a14 d15
  have a16 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a15 d16
  have a17 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a16 d17
  have a18 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a17 d18
  have a19 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a18 d19
  have a20 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a19 d20
  have a21 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a20 d21
  have a22 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a21 d22
  have a23 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a22 d23
  have a24 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a23 d24
  have a25 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 * 202693 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a24 d25
  have a26 : 2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 * 202693 ^ 2 * 1376173 ^ 2 ∣ k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a25 d26
  have b : 2 * (2287 ^ 2 * 4903 ^ 2 * 5419 ^ 2 * 14479 ^ 2 * 98299 ^ 2 * 101347 ^ 2 * 304039 ^ 2 * 688087 ^ 2 * 5 ^ 2 * 13 ^ 2 * 29 ^ 2 * 37 ^ 2 * 173 ^ 2 * 229 ^ 2 * 509 ^ 2 * 1549 ^ 2 * 1597 ^ 2 * 3557 ^ 2 * 3613 ^ 2 * 4789 ^ 2 * 10837 ^ 2 * 22877 ^ 2 * 86869 ^ 2 * 152909 ^ 2 * 196597 ^ 2 * 202693 ^ 2 * 1376173 ^ 2) ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 a26
  obtain ⟨j, rfl⟩ := b
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · simp [h0] at hk0
    · exact h0
  exact h2' j hj

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
