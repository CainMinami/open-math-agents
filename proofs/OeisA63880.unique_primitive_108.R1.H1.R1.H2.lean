import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1

-- Step OeisA63880.unique_primitive_108.R1.H1.R1.H2: hypothesis H2 of reduction
-- OeisA63880.unique_primitive_108.R1.H1.R1 (one even and one odd exponent).
/-!
No solution of s(2^a) s(q^b) s(r^c) = 2 (2^a+1)(q^b+1)(r^c+1) with distinct primes q, r >= 5,
a >= 2, b even >= 2 and c odd >= 3, where s is the sum of divisors.

Write s = s(2^a), S = s(q^b), Q = q^b, c = 2l+1, E = sum of r^(2i) over i <= l, N = (r^c+1)/(r+1).
Then s(r^c) = (r+1) E, (r-1) E = r N - 1 and s S E = 2 (2^a+1)(Q+1) N.
* s and S are odd and Q+1 is even, so 4 divides E. As E = l+1 modulo 4, l >= 3 and N >= r^5 (r-1).
* S >= Q+1 gives s < 3r-2, hence s <= 3r-6 by parity and because 3 does not divide s+1.
* With D = (s+3)(q+r-1) - 3qr and W = r s S - (r-1)(s+3)(Q+1) we have N W = s S and
  W (D N - s q) = s (s+3)(r-1)(q+1). So W, D N - s q and D are positive, q <= r (r-2), and
  N <= D N <= s (s+3)(r-1)(q+1) + s q < r^5 (r-1).
-/

theorem oeisA63880_evenOdd_core {q r s S S' Q : ℤ} {a l : ℕ} (eqn : s*S*S' = 2*((2^a+1)*(Q+1)*(r^(2*l+1)+1)))
    (S1 : S*q+1 = S+q*Q) (hq : 5 ≤ q) (hr : 5 ≤ r) (hQ : q ≤ Q) (hQo : Odd Q) (hro : Odd r)
    (hSo : Odd S) (S0 : s*2+1 = s+2*2^a) (S2 : S'*r+1 = S'+r*r^(2*l+1)) : False := by
  obtain ⟨N, hN⟩ := (odd_two_mul_add_one l).add_dvd_pow_add_pow r 1
  rw [one_pow] at hN
  have hg := geom_sum_mul (r^2) (l+1)
  have h2 : ∀ i, (r^2)^i % 4 = 1 := fun i => pow_right_comm r 2 i ▸ Int.sq_mod_four_eq_one_of_odd hro.pow
  have hEm : (∑ i ∈ Finset.range (l+1), (r^2)^i) % 4 = (l+1) % 4 := by simp [Finset.sum_int_mod, h2]
  generalize ∑ i ∈ Finset.range (l+1), (r^2)^i = E at hg hEm
  have hE : (r-1)*E = r*N-1 := mul_left_cancel₀ (by omega : r+1 ≠ 0) (by linear_combination hg + r*hN)
  rw [show S' = (r+1)*E from mul_left_cancel₀ (by omega : r-1 ≠ 0) (by linear_combination S2 - hg), hN] at eqn
  have e : s*S*E = 2*((2^a+1)*(Q+1)*N) :=
    mul_left_cancel₀ (by omega : r+1 ≠ 0) (by linear_combination eqn)
  have hs : 0 < s := by linarith [pow_pos (two_pos : (0:ℤ) < 2) a]
  have h4 : 4 ∣ E := ((Int.isCoprime_two_left.2 ((show Odd s from ⟨2^a-1, by omega⟩).mul hSo)).pow_left
    (m := 2)).dvd_of_dvd_mul_left (e ▸ mul_dvd_mul_left 2 ((hQo.add_one.two_dvd.mul_left _).mul_right N))
  have : 3 ≤ l := by omega
  have hN7 : r^5*(r-1) ≤ N := le_of_mul_le_mul_left (a := r+1) (by
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ r) (by omega : 7 ≤ 2*l+1),
      pow_nonneg (by linarith : 0 ≤ r) 5]) (by linarith)
  have h3r : 3*r ≤ N := by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 5) hr 5, hN7, hr]
  have F : s*S*(r*N-1) = (s+3)*(Q+1)*((r-1)*N) := by
    linear_combination (r-1)*e - (r-1)*(Q+1)*N*S0 - s*S*hE
  have hS1 : Q+1 ≤ S := le_of_mul_le_mul_left (a := q-1) (by linarith) (by linarith)
  have h5 := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hS1 (mul_nonneg hs.le
    (by nlinarith only [h3r, hr] : 0 ≤ r*N-1))).trans_eq (by linear_combination F : _ = (s+3)*((r-1)*N)*(Q+1)))
    (by linarith : 0 < Q+1)
  have h6 := lt_of_mul_lt_mul_right (a := N-1) (by linarith : s*(N-1) < (3*r-2)*(N-1)) (by linarith)
  have : ¬ (3:ℤ) ∣ 2*2^a := pow_succ' (2:ℤ) a ▸ mt Int.prime_three.dvd_of_dvd_pow (by decide)
  have := Int.odd_iff.1 hro
  have h7 : s ≤ 3*r-6 := by omega
  set W := r*s*S - (r-1)*(s+3)*(Q+1) with hW
  have hNW : N*W = s*S := by rw [hW]; linear_combination F
  have hW0 : 0 < W := pos_of_mul_pos_right (a := N) (by rw [hNW]; exact mul_pos hs (by omega)) (by omega)
  set D := (s+3)*(q+r-1) - 3*q*r with hD
  have hX : W*(D*N - s*q) = s*(s+3)*(r-1)*(q+1) := by
    linear_combination D*hNW + s*S*hD - s*q*hW - s*(s+3)*(r-1)*S1
  have hr1 : 0 < r-1 := by linarith
  have hX0 : 0 < D*N - s*q := pos_of_mul_pos_right (a := W) (by rw [hX]; positivity) hW0.le
  have hD0 : 0 < D := pos_of_mul_pos_left (b := N) (by nlinarith only [hX0, hs, hq]) (by omega)
  have hq2 : q ≤ r*(r-2) := by nlinarith only [hD0, hD, h7, hq, hr]
  have : 0 ≤ 3*r-6 := by linarith
  have h3 : s*(q+1)*((s+3)*(r-1)+1) ≤ (3*r-6)*r^2*((3*r-3)*(r-1)+1) := by
    gcongr <;> linarith
  have h8 : (3*r-6)*((3*r-3)*(r-1)+1) < r^3*(r-1) := by nlinarith only [hr, sq_nonneg (r*(r-5))]
  linarith [mul_lt_mul_of_pos_right h8 (by positivity : 0 < r^2),
    le_mul_of_one_le_left (by linarith : 0 ≤ N) hD0, le_mul_of_one_le_left hX0.le hW0]

open scoped ArithmeticFunction.sigma in
open OMA.R_OeisA63880_unique_primitive_108_R1 in
theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H2 := by
  intro a b c q r hq hr hq5 hr5 hqr ha hb hc hbe hco eqn
  obtain ⟨k, rfl⟩ := hbe
  obtain ⟨l, rfl⟩ := hco
  have hqo := hq.odd_of_ne_two (by omega)
  have hSo : Odd (σ 1 (q^(k+k))) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq, Finset.odd_sum_iff_odd_card_odd]
    simp [hqo.pow]
  have S1 := sigma_geom (a := k+k) hq
  zify at S1 eqn
  exact oeisA63880_evenOdd_core eqn S1 (mod_cast hq5) (mod_cast hr5) (mod_cast Nat.le_self_pow (by omega : k+k ≠ 0) q)
    (mod_cast hqo.pow) (hr.odd_of_ne_two (by omega)).natCast hSo.natCast
    (mod_cast sigma_geom Nat.prime_two) (mod_cast sigma_geom hr)
