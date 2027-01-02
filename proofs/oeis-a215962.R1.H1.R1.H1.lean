import OMAReductions.R_oeis_a215962_R1_H1_R1

/-!
# Step H1: the square-root test for `1 + b ^ 16384`

With `m = b ^ 8192` we have `1 + b ^ 16384 = 1 + m * m`. A prime `p ≤ m` dividing `1 + m * m`
cannot equal it, so primality excludes such divisors. Conversely, if `1 + m * m` is composite
its least prime factor `q` has `q ^ 2 ≤ 1 + m * m`, hence `q ≤ m`.
-/

theorem OMA.solution : OMA.R_oeis_a215962_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a215962_R1_H1_R1.H1
  intro b hb
  have hN : 1 + b ^ 16384 = 1 + b ^ 8192 * b ^ 8192 := by rw [← pow_add]
  have hm1 : 1 < b ^ 8192 := Nat.one_lt_pow (by norm_num) hb
  rw [hN]
  constructor
  · intro hP p hp hle hd
    have he := (Nat.prime_dvd_prime_iff_eq hp hP).mp hd
    nlinarith
  · intro h
    by_contra hnp
    have hpos : 0 < 1 + b ^ 8192 * b ^ 8192 := by positivity
    have hne1 : 1 + b ^ 8192 * b ^ 8192 ≠ 1 := by nlinarith
    have hsq := Nat.minFac_sq_le_self hpos hnp
    apply h _ (Nat.minFac_prime hne1) _ (Nat.minFac_dvd _)
    by_contra hgt
    push_neg at hgt
    nlinarith
