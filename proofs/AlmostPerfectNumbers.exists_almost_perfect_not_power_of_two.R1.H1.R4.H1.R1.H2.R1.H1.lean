import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1_H2_R1
import Mathlib

-- Credit: @s618392
-- Finite check for odd k with 306 ≤ k ≤ 609 and 3 not dividing k.
-- Instance: k = 307. It is odd, not divisible by 3, sigma(307^2) = 94557,
-- 4 divides 94556, and 1 + 3 * 94557 = 283672 is not 4 * 307^2 = 376996.

open scoped ArithmeticFunction.sigma

private theorem ap_c307 : ¬ (1 + 3 * σ 1 (307 ^ 2) = 4 * 307 ^ 2) := by
  have h : σ 1 (307 ^ 2) = 94557 := by
    rw [show (307 : ℕ) ^ 2 = 307 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c311 : ¬ (1 + 3 * σ 1 (311 ^ 2) = 4 * 311 ^ 2) := by
  have h : σ 1 (311 ^ 2) = 97033 := by
    rw [show (311 : ℕ) ^ 2 = 311 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c313 : ¬ (1 + 3 * σ 1 (313 ^ 2) = 4 * 313 ^ 2) := by
  have h : σ 1 (313 ^ 2) = 98283 := by
    rw [show (313 : ℕ) ^ 2 = 313 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c317 : ¬ (1 + 3 * σ 1 (317 ^ 2) = 4 * 317 ^ 2) := by
  have h : σ 1 (317 ^ 2) = 100807 := by
    rw [show (317 : ℕ) ^ 2 = 317 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c319 : ¬ (1 + 3 * σ 1 (319 ^ 2) = 4 * 319 ^ 2) := by
  have h : σ 1 (319 ^ 2) = 115843 := by
    rw [show (319 : ℕ) ^ 2 = 11 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c323 : ¬ (1 + 3 * σ 1 (323 ^ 2) = 4 * 323 ^ 2) := by
  have h : σ 1 (323 ^ 2) = 116967 := by
    rw [show (323 : ℕ) ^ 2 = 17 ^ 2 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c325 : ¬ (1 + 3 * σ 1 (325 ^ 2) = 4 * 325 ^ 2) := by
  have h : σ 1 (325 ^ 2) = 142923 := by
    rw [show (325 : ℕ) ^ 2 = 5 ^ 4 * 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c329 : ¬ (1 + 3 * σ 1 (329 ^ 2) = 4 * 329 ^ 2) := by
  have h : σ 1 (329 ^ 2) = 128649 := by
    rw [show (329 : ℕ) ^ 2 = 7 ^ 2 * 47 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c331 : ¬ (1 + 3 * σ 1 (331 ^ 2) = 4 * 331 ^ 2) := by
  have h : σ 1 (331 ^ 2) = 109893 := by
    rw [show (331 : ℕ) ^ 2 = 331 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c335 : ¬ (1 + 3 * σ 1 (335 ^ 2) = 4 * 335 ^ 2) := by
  have h : σ 1 (335 ^ 2) = 141267 := by
    rw [show (335 : ℕ) ^ 2 = 5 ^ 2 * 67 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c337 : ¬ (1 + 3 * σ 1 (337 ^ 2) = 4 * 337 ^ 2) := by
  have h : σ 1 (337 ^ 2) = 113907 := by
    rw [show (337 : ℕ) ^ 2 = 337 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c341 : ¬ (1 + 3 * σ 1 (341 ^ 2) = 4 * 341 ^ 2) := by
  have h : σ 1 (341 ^ 2) = 132069 := by
    rw [show (341 : ℕ) ^ 2 = 11 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c343 : ¬ (1 + 3 * σ 1 (343 ^ 2) = 4 * 343 ^ 2) := by
  have h : σ 1 (343 ^ 2) = 137257 := by
    rw [show (343 : ℕ) ^ 2 = 7 ^ 6 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c347 : ¬ (1 + 3 * σ 1 (347 ^ 2) = 4 * 347 ^ 2) := by
  have h : σ 1 (347 ^ 2) = 120757 := by
    rw [show (347 : ℕ) ^ 2 = 347 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c349 : ¬ (1 + 3 * σ 1 (349 ^ 2) = 4 * 349 ^ 2) := by
  have h : σ 1 (349 ^ 2) = 122151 := by
    rw [show (349 : ℕ) ^ 2 = 349 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c353 : ¬ (1 + 3 * σ 1 (353 ^ 2) = 4 * 353 ^ 2) := by
  have h : σ 1 (353 ^ 2) = 124963 := by
    rw [show (353 : ℕ) ^ 2 = 353 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c355 : ¬ (1 + 3 * σ 1 (355 ^ 2) = 4 * 355 ^ 2) := by
  have h : σ 1 (355 ^ 2) = 158503 := by
    rw [show (355 : ℕ) ^ 2 = 5 ^ 2 * 71 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c359 : ¬ (1 + 3 * σ 1 (359 ^ 2) = 4 * 359 ^ 2) := by
  have h : σ 1 (359 ^ 2) = 129241 := by
    rw [show (359 : ℕ) ^ 2 = 359 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c361 : ¬ (1 + 3 * σ 1 (361 ^ 2) = 4 * 361 ^ 2) := by
  have h : σ 1 (361 ^ 2) = 137561 := by
    rw [show (361 : ℕ) ^ 2 = 19 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c365 : ¬ (1 + 3 * σ 1 (365 ^ 2) = 4 * 365 ^ 2) := by
  have h : σ 1 (365 ^ 2) = 167493 := by
    rw [show (365 : ℕ) ^ 2 = 5 ^ 2 * 73 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c367 : ¬ (1 + 3 * σ 1 (367 ^ 2) = 4 * 367 ^ 2) := by
  have h : σ 1 (367 ^ 2) = 135057 := by
    rw [show (367 : ℕ) ^ 2 = 367 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c371 : ¬ (1 + 3 * σ 1 (371 ^ 2) = 4 * 371 ^ 2) := by
  have h : σ 1 (371 ^ 2) = 163191 := by
    rw [show (371 : ℕ) ^ 2 = 7 ^ 2 * 53 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c373 : ¬ (1 + 3 * σ 1 (373 ^ 2) = 4 * 373 ^ 2) := by
  have h : σ 1 (373 ^ 2) = 139503 := by
    rw [show (373 : ℕ) ^ 2 = 373 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c377 : ¬ (1 + 3 * σ 1 (377 ^ 2) = 4 * 377 ^ 2) := by
  have h : σ 1 (377 ^ 2) = 159393 := by
    rw [show (377 : ℕ) ^ 2 = 13 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c379 : ¬ (1 + 3 * σ 1 (379 ^ 2) = 4 * 379 ^ 2) := by
  have h : σ 1 (379 ^ 2) = 144021 := by
    rw [show (379 : ℕ) ^ 2 = 379 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c383 : ¬ (1 + 3 * σ 1 (383 ^ 2) = 4 * 383 ^ 2) := by
  have h : σ 1 (383 ^ 2) = 147073 := by
    rw [show (383 : ℕ) ^ 2 = 383 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c385 : ¬ (1 + 3 * σ 1 (385 ^ 2) = 4 * 385 ^ 2) := by
  have h : σ 1 (385 ^ 2) = 235011 := by
    rw [show (385 : ℕ) ^ 2 = (5 ^ 2 * 7 ^ 2) * 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c389 : ¬ (1 + 3 * σ 1 (389 ^ 2) = 4 * 389 ^ 2) := by
  have h : σ 1 (389 ^ 2) = 151711 := by
    rw [show (389 : ℕ) ^ 2 = 389 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c391 : ¬ (1 + 3 * σ 1 (391 ^ 2) = 4 * 391 ^ 2) := by
  have h : σ 1 (391 ^ 2) = 169771 := by
    rw [show (391 : ℕ) ^ 2 = 17 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c395 : ¬ (1 + 3 * σ 1 (395 ^ 2) = 4 * 395 ^ 2) := by
  have h : σ 1 (395 ^ 2) = 195951 := by
    rw [show (395 : ℕ) ^ 2 = 5 ^ 2 * 79 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c397 : ¬ (1 + 3 * σ 1 (397 ^ 2) = 4 * 397 ^ 2) := by
  have h : σ 1 (397 ^ 2) = 158007 := by
    rw [show (397 : ℕ) ^ 2 = 397 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c401 : ¬ (1 + 3 * σ 1 (401 ^ 2) = 4 * 401 ^ 2) := by
  have h : σ 1 (401 ^ 2) = 161203 := by
    rw [show (401 : ℕ) ^ 2 = 401 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c403 : ¬ (1 + 3 * σ 1 (403 ^ 2) = 4 * 403 ^ 2) := by
  have h : σ 1 (403 ^ 2) = 181719 := by
    rw [show (403 : ℕ) ^ 2 = 13 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c407 : ¬ (1 + 3 * σ 1 (407 ^ 2) = 4 * 407 ^ 2) := by
  have h : σ 1 (407 ^ 2) = 187131 := by
    rw [show (407 : ℕ) ^ 2 = 11 ^ 2 * 37 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c409 : ¬ (1 + 3 * σ 1 (409 ^ 2) = 4 * 409 ^ 2) := by
  have h : σ 1 (409 ^ 2) = 167691 := by
    rw [show (409 : ℕ) ^ 2 = 409 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c413 : ¬ (1 + 3 * σ 1 (413 ^ 2) = 4 * 413 ^ 2) := by
  have h : σ 1 (413 ^ 2) = 201837 := by
    rw [show (413 : ℕ) ^ 2 = 7 ^ 2 * 59 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c415 : ¬ (1 + 3 * σ 1 (415 ^ 2) = 4 * 415 ^ 2) := by
  have h : σ 1 (415 ^ 2) = 216163 := by
    rw [show (415 : ℕ) ^ 2 = 5 ^ 2 * 83 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c419 : ¬ (1 + 3 * σ 1 (419 ^ 2) = 4 * 419 ^ 2) := by
  have h : σ 1 (419 ^ 2) = 175981 := by
    rw [show (419 : ℕ) ^ 2 = 419 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c421 : ¬ (1 + 3 * σ 1 (421 ^ 2) = 4 * 421 ^ 2) := by
  have h : σ 1 (421 ^ 2) = 177663 := by
    rw [show (421 : ℕ) ^ 2 = 421 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c425 : ¬ (1 + 3 * σ 1 (425 ^ 2) = 4 * 425 ^ 2) := by
  have h : σ 1 (425 ^ 2) = 239767 := by
    rw [show (425 : ℕ) ^ 2 = 5 ^ 4 * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c427 : ¬ (1 + 3 * σ 1 (427 ^ 2) = 4 * 427 ^ 2) := by
  have h : σ 1 (427 ^ 2) = 215631 := by
    rw [show (427 : ℕ) ^ 2 = 7 ^ 2 * 61 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c431 : ¬ (1 + 3 * σ 1 (431 ^ 2) = 4 * 431 ^ 2) := by
  have h : σ 1 (431 ^ 2) = 186193 := by
    rw [show (431 : ℕ) ^ 2 = 431 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c433 : ¬ (1 + 3 * σ 1 (433 ^ 2) = 4 * 433 ^ 2) := by
  have h : σ 1 (433 ^ 2) = 187923 := by
    rw [show (433 : ℕ) ^ 2 = 433 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c437 : ¬ (1 + 3 * σ 1 (437 ^ 2) = 4 * 437 ^ 2) := by
  have h : σ 1 (437 ^ 2) = 210693 := by
    rw [show (437 : ℕ) ^ 2 = 19 ^ 2 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c439 : ¬ (1 + 3 * σ 1 (439 ^ 2) = 4 * 439 ^ 2) := by
  have h : σ 1 (439 ^ 2) = 193161 := by
    rw [show (439 : ℕ) ^ 2 = 439 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c443 : ¬ (1 + 3 * σ 1 (443 ^ 2) = 4 * 443 ^ 2) := by
  have h : σ 1 (443 ^ 2) = 196693 := by
    rw [show (443 : ℕ) ^ 2 = 443 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c445 : ¬ (1 + 3 * σ 1 (445 ^ 2) = 4 * 445 ^ 2) := by
  have h : σ 1 (445 ^ 2) = 248341 := by
    rw [show (445 : ℕ) ^ 2 = 5 ^ 2 * 89 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c449 : ¬ (1 + 3 * σ 1 (449 ^ 2) = 4 * 449 ^ 2) := by
  have h : σ 1 (449 ^ 2) = 202051 := by
    rw [show (449 : ℕ) ^ 2 = 449 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c451 : ¬ (1 + 3 * σ 1 (451 ^ 2) = 4 * 451 ^ 2) := by
  have h : σ 1 (451 ^ 2) = 229159 := by
    rw [show (451 : ℕ) ^ 2 = 11 ^ 2 * 41 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c455 : ¬ (1 + 3 * σ 1 (455 ^ 2) = 4 * 455 ^ 2) := by
  have h : σ 1 (455 ^ 2) = 323361 := by
    rw [show (455 : ℕ) ^ 2 = (5 ^ 2 * 7 ^ 2) * 13 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c457 : ¬ (1 + 3 * σ 1 (457 ^ 2) = 4 * 457 ^ 2) := by
  have h : σ 1 (457 ^ 2) = 209307 := by
    rw [show (457 : ℕ) ^ 2 = 457 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c461 : ¬ (1 + 3 * σ 1 (461 ^ 2) = 4 * 461 ^ 2) := by
  have h : σ 1 (461 ^ 2) = 212983 := by
    rw [show (461 : ℕ) ^ 2 = 461 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c463 : ¬ (1 + 3 * σ 1 (463 ^ 2) = 4 * 463 ^ 2) := by
  have h : σ 1 (463 ^ 2) = 214833 := by
    rw [show (463 : ℕ) ^ 2 = 463 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c467 : ¬ (1 + 3 * σ 1 (467 ^ 2) = 4 * 467 ^ 2) := by
  have h : σ 1 (467 ^ 2) = 218557 := by
    rw [show (467 : ℕ) ^ 2 = 467 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c469 : ¬ (1 + 3 * σ 1 (469 ^ 2) = 4 * 469 ^ 2) := by
  have h : σ 1 (469 ^ 2) = 259749 := by
    rw [show (469 : ℕ) ^ 2 = 7 ^ 2 * 67 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c473 : ¬ (1 + 3 * σ 1 (473 ^ 2) = 4 * 473 ^ 2) := by
  have h : σ 1 (473 ^ 2) = 251769 := by
    rw [show (473 : ℕ) ^ 2 = 11 ^ 2 * 43 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c475 : ¬ (1 + 3 * σ 1 (475 ^ 2) = 4 * 475 ^ 2) := by
  have h : σ 1 (475 ^ 2) = 297561 := by
    rw [show (475 : ℕ) ^ 2 = 5 ^ 4 * 19 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c479 : ¬ (1 + 3 * σ 1 (479 ^ 2) = 4 * 479 ^ 2) := by
  have h : σ 1 (479 ^ 2) = 229921 := by
    rw [show (479 : ℕ) ^ 2 = 479 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c481 : ¬ (1 + 3 * σ 1 (481 ^ 2) = 4 * 481 ^ 2) := by
  have h : σ 1 (481 ^ 2) = 257481 := by
    rw [show (481 : ℕ) ^ 2 = 13 ^ 2 * 37 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c485 : ¬ (1 + 3 * σ 1 (485 ^ 2) = 4 * 485 ^ 2) := by
  have h : σ 1 (485 ^ 2) = 294717 := by
    rw [show (485 : ℕ) ^ 2 = 5 ^ 2 * 97 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c487 : ¬ (1 + 3 * σ 1 (487 ^ 2) = 4 * 487 ^ 2) := by
  have h : σ 1 (487 ^ 2) = 237657 := by
    rw [show (487 : ℕ) ^ 2 = 487 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c491 : ¬ (1 + 3 * σ 1 (491 ^ 2) = 4 * 491 ^ 2) := by
  have h : σ 1 (491 ^ 2) = 241573 := by
    rw [show (491 : ℕ) ^ 2 = 491 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c493 : ¬ (1 + 3 * σ 1 (493 ^ 2) = 4 * 493 ^ 2) := by
  have h : σ 1 (493 ^ 2) = 267397 := by
    rw [show (493 : ℕ) ^ 2 = 17 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c497 : ¬ (1 + 3 * σ 1 (497 ^ 2) = 4 * 497 ^ 2) := by
  have h : σ 1 (497 ^ 2) = 291441 := by
    rw [show (497 : ℕ) ^ 2 = 7 ^ 2 * 71 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c499 : ¬ (1 + 3 * σ 1 (499 ^ 2) = 4 * 499 ^ 2) := by
  have h : σ 1 (499 ^ 2) = 249501 := by
    rw [show (499 : ℕ) ^ 2 = 499 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c503 : ¬ (1 + 3 * σ 1 (503 ^ 2) = 4 * 503 ^ 2) := by
  have h : σ 1 (503 ^ 2) = 253513 := by
    rw [show (503 : ℕ) ^ 2 = 503 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c505 : ¬ (1 + 3 * σ 1 (505 ^ 2) = 4 * 505 ^ 2) := by
  have h : σ 1 (505 ^ 2) = 319393 := by
    rw [show (505 : ℕ) ^ 2 = 5 ^ 2 * 101 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c509 : ¬ (1 + 3 * σ 1 (509 ^ 2) = 4 * 509 ^ 2) := by
  have h : σ 1 (509 ^ 2) = 259591 := by
    rw [show (509 : ℕ) ^ 2 = 509 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c511 : ¬ (1 + 3 * σ 1 (511 ^ 2) = 4 * 511 ^ 2) := by
  have h : σ 1 (511 ^ 2) = 307971 := by
    rw [show (511 : ℕ) ^ 2 = 7 ^ 2 * 73 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c515 : ¬ (1 + 3 * σ 1 (515 ^ 2) = 4 * 515 ^ 2) := by
  have h : σ 1 (515 ^ 2) = 332103 := by
    rw [show (515 : ℕ) ^ 2 = 5 ^ 2 * 103 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c517 : ¬ (1 + 3 * σ 1 (517 ^ 2) = 4 * 517 ^ 2) := by
  have h : σ 1 (517 ^ 2) = 300181 := by
    rw [show (517 : ℕ) ^ 2 = 11 ^ 2 * 47 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c521 : ¬ (1 + 3 * σ 1 (521 ^ 2) = 4 * 521 ^ 2) := by
  have h : σ 1 (521 ^ 2) = 271963 := by
    rw [show (521 : ℕ) ^ 2 = 521 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c523 : ¬ (1 + 3 * σ 1 (523 ^ 2) = 4 * 523 ^ 2) := by
  have h : σ 1 (523 ^ 2) = 274053 := by
    rw [show (523 : ℕ) ^ 2 = 523 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c527 : ¬ (1 + 3 * σ 1 (527 ^ 2) = 4 * 527 ^ 2) := by
  have h : σ 1 (527 ^ 2) = 304851 := by
    rw [show (527 : ℕ) ^ 2 = 17 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c529 : ¬ (1 + 3 * σ 1 (529 ^ 2) = 4 * 529 ^ 2) := by
  have h : σ 1 (529 ^ 2) = 292561 := by
    rw [show (529 : ℕ) ^ 2 = 23 ^ 4 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c533 : ¬ (1 + 3 * σ 1 (533 ^ 2) = 4 * 533 ^ 2) := by
  have h : σ 1 (533 ^ 2) = 315309 := by
    rw [show (533 : ℕ) ^ 2 = 13 ^ 2 * 41 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c535 : ¬ (1 + 3 * σ 1 (535 ^ 2) = 4 * 535 ^ 2) := by
  have h : σ 1 (535 ^ 2) = 358267 := by
    rw [show (535 : ℕ) ^ 2 = 5 ^ 2 * 107 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c539 : ¬ (1 + 3 * σ 1 (539 ^ 2) = 4 * 539 ^ 2) := by
  have h : σ 1 (539 ^ 2) = 372533 := by
    rw [show (539 : ℕ) ^ 2 = 7 ^ 4 * 11 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c541 : ¬ (1 + 3 * σ 1 (541 ^ 2) = 4 * 541 ^ 2) := by
  have h : σ 1 (541 ^ 2) = 293223 := by
    rw [show (541 : ℕ) ^ 2 = 541 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c545 : ¬ (1 + 3 * σ 1 (545 ^ 2) = 4 * 545 ^ 2) := by
  have h : σ 1 (545 ^ 2) = 371721 := by
    rw [show (545 : ℕ) ^ 2 = 5 ^ 2 * 109 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c547 : ¬ (1 + 3 * σ 1 (547 ^ 2) = 4 * 547 ^ 2) := by
  have h : σ 1 (547 ^ 2) = 299757 := by
    rw [show (547 : ℕ) ^ 2 = 547 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c551 : ¬ (1 + 3 * σ 1 (551 ^ 2) = 4 * 551 ^ 2) := by
  have h : σ 1 (551 ^ 2) = 331851 := by
    rw [show (551 : ℕ) ^ 2 = 19 ^ 2 * 29 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c553 : ¬ (1 + 3 * σ 1 (553 ^ 2) = 4 * 553 ^ 2) := by
  have h : σ 1 (553 ^ 2) = 360297 := by
    rw [show (553 : ℕ) ^ 2 = 7 ^ 2 * 79 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c557 : ¬ (1 + 3 * σ 1 (557 ^ 2) = 4 * 557 ^ 2) := by
  have h : σ 1 (557 ^ 2) = 310807 := by
    rw [show (557 : ℕ) ^ 2 = 557 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c559 : ¬ (1 + 3 * σ 1 (559 ^ 2) = 4 * 559 ^ 2) := by
  have h : σ 1 (559 ^ 2) = 346419 := by
    rw [show (559 : ℕ) ^ 2 = 13 ^ 2 * 43 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c563 : ¬ (1 + 3 * σ 1 (563 ^ 2) = 4 * 563 ^ 2) := by
  have h : σ 1 (563 ^ 2) = 317533 := by
    rw [show (563 : ℕ) ^ 2 = 563 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c565 : ¬ (1 + 3 * σ 1 (565 ^ 2) = 4 * 565 ^ 2) := by
  have h : σ 1 (565 ^ 2) = 399373 := by
    rw [show (565 : ℕ) ^ 2 = 5 ^ 2 * 113 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c569 : ¬ (1 + 3 * σ 1 (569 ^ 2) = 4 * 569 ^ 2) := by
  have h : σ 1 (569 ^ 2) = 324331 := by
    rw [show (569 : ℕ) ^ 2 = 569 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c571 : ¬ (1 + 3 * σ 1 (571 ^ 2) = 4 * 571 ^ 2) := by
  have h : σ 1 (571 ^ 2) = 326613 := by
    rw [show (571 : ℕ) ^ 2 = 571 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c575 : ¬ (1 + 3 * σ 1 (575 ^ 2) = 4 * 575 ^ 2) := by
  have h : σ 1 (575 ^ 2) = 431893 := by
    rw [show (575 : ℕ) ^ 2 = 5 ^ 4 * 23 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c577 : ¬ (1 + 3 * σ 1 (577 ^ 2) = 4 * 577 ^ 2) := by
  have h : σ 1 (577 ^ 2) = 333507 := by
    rw [show (577 : ℕ) ^ 2 = 577 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c581 : ¬ (1 + 3 * σ 1 (581 ^ 2) = 4 * 581 ^ 2) := by
  have h : σ 1 (581 ^ 2) = 397461 := by
    rw [show (581 : ℕ) ^ 2 = 7 ^ 2 * 83 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c583 : ¬ (1 + 3 * σ 1 (583 ^ 2) = 4 * 583 ^ 2) := by
  have h : σ 1 (583 ^ 2) = 380779 := by
    rw [show (583 : ℕ) ^ 2 = 11 ^ 2 * 53 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c587 : ¬ (1 + 3 * σ 1 (587 ^ 2) = 4 * 587 ^ 2) := by
  have h : σ 1 (587 ^ 2) = 345157 := by
    rw [show (587 : ℕ) ^ 2 = 587 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c589 : ¬ (1 + 3 * σ 1 (589 ^ 2) = 4 * 589 ^ 2) := by
  have h : σ 1 (589 ^ 2) = 378333 := by
    rw [show (589 : ℕ) ^ 2 = 19 ^ 2 * 31 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c593 : ¬ (1 + 3 * σ 1 (593 ^ 2) = 4 * 593 ^ 2) := by
  have h : σ 1 (593 ^ 2) = 352243 := by
    rw [show (593 : ℕ) ^ 2 = 593 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c595 : ¬ (1 + 3 * σ 1 (595 ^ 2) = 4 * 595 ^ 2) := by
  have h : σ 1 (595 ^ 2) = 542469 := by
    rw [show (595 : ℕ) ^ 2 = (5 ^ 2 * 7 ^ 2) * 17 ^ 2 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c599 : ¬ (1 + 3 * σ 1 (599 ^ 2) = 4 * 599 ^ 2) := by
  have h : σ 1 (599 ^ 2) = 359401 := by
    rw [show (599 : ℕ) ^ 2 = 599 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c601 : ¬ (1 + 3 * σ 1 (601 ^ 2) = 4 * 601 ^ 2) := by
  have h : σ 1 (601 ^ 2) = 361803 := by
    rw [show (601 : ℕ) ^ 2 = 601 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c605 : ¬ (1 + 3 * σ 1 (605 ^ 2) = 4 * 605 ^ 2) := by
  have h : σ 1 (605 ^ 2) = 499255 := by
    rw [show (605 : ℕ) ^ 2 = 5 ^ 2 * 11 ^ 4 by norm_num]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num), ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_c607 : ¬ (1 + 3 * σ 1 (607 ^ 2) = 4 * 607 ^ 2) := by
  have h : σ 1 (607 ^ 2) = 369057 := by
    rw [show (607 : ℕ) ^ 2 = 607 ^ 2 by norm_num]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [h]; norm_num

private theorem ap_ch153 (P : ℕ → Prop) (h307 : P 307) (h311 : P 311) (h313 : P 313) (h317 : P 317) (h319 : P 319) (h323 : P 323) (h325 : P 325) (h329 : P 329) (h331 : P 331) (h335 : P 335) (m : ℕ) (h1 : 153 ≤ m) (h2 : m ≤ 167)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h307
  · exact absurd h3 (by decide)
  · exact h311
  · exact h313
  · exact absurd h3 (by decide)
  · exact h317
  · exact h319
  · exact absurd h3 (by decide)
  · exact h323
  · exact h325
  · exact absurd h3 (by decide)
  · exact h329
  · exact h331
  · exact absurd h3 (by decide)
  · exact h335


private theorem ap_ch168 (P : ℕ → Prop) (h337 : P 337) (h341 : P 341) (h343 : P 343) (h347 : P 347) (h349 : P 349) (h353 : P 353) (h355 : P 355) (h359 : P 359) (h361 : P 361) (h365 : P 365) (m : ℕ) (h1 : 168 ≤ m) (h2 : m ≤ 182)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h337
  · exact absurd h3 (by decide)
  · exact h341
  · exact h343
  · exact absurd h3 (by decide)
  · exact h347
  · exact h349
  · exact absurd h3 (by decide)
  · exact h353
  · exact h355
  · exact absurd h3 (by decide)
  · exact h359
  · exact h361
  · exact absurd h3 (by decide)
  · exact h365


private theorem ap_ch183 (P : ℕ → Prop) (h367 : P 367) (h371 : P 371) (h373 : P 373) (h377 : P 377) (h379 : P 379) (h383 : P 383) (h385 : P 385) (h389 : P 389) (h391 : P 391) (h395 : P 395) (m : ℕ) (h1 : 183 ≤ m) (h2 : m ≤ 197)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h367
  · exact absurd h3 (by decide)
  · exact h371
  · exact h373
  · exact absurd h3 (by decide)
  · exact h377
  · exact h379
  · exact absurd h3 (by decide)
  · exact h383
  · exact h385
  · exact absurd h3 (by decide)
  · exact h389
  · exact h391
  · exact absurd h3 (by decide)
  · exact h395


private theorem ap_ch198 (P : ℕ → Prop) (h397 : P 397) (h401 : P 401) (h403 : P 403) (h407 : P 407) (h409 : P 409) (h413 : P 413) (h415 : P 415) (h419 : P 419) (h421 : P 421) (h425 : P 425) (m : ℕ) (h1 : 198 ≤ m) (h2 : m ≤ 212)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h397
  · exact absurd h3 (by decide)
  · exact h401
  · exact h403
  · exact absurd h3 (by decide)
  · exact h407
  · exact h409
  · exact absurd h3 (by decide)
  · exact h413
  · exact h415
  · exact absurd h3 (by decide)
  · exact h419
  · exact h421
  · exact absurd h3 (by decide)
  · exact h425


private theorem ap_ch213 (P : ℕ → Prop) (h427 : P 427) (h431 : P 431) (h433 : P 433) (h437 : P 437) (h439 : P 439) (h443 : P 443) (h445 : P 445) (h449 : P 449) (h451 : P 451) (h455 : P 455) (m : ℕ) (h1 : 213 ≤ m) (h2 : m ≤ 227)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h427
  · exact absurd h3 (by decide)
  · exact h431
  · exact h433
  · exact absurd h3 (by decide)
  · exact h437
  · exact h439
  · exact absurd h3 (by decide)
  · exact h443
  · exact h445
  · exact absurd h3 (by decide)
  · exact h449
  · exact h451
  · exact absurd h3 (by decide)
  · exact h455


private theorem ap_ch228 (P : ℕ → Prop) (h457 : P 457) (h461 : P 461) (h463 : P 463) (h467 : P 467) (h469 : P 469) (h473 : P 473) (h475 : P 475) (h479 : P 479) (h481 : P 481) (h485 : P 485) (m : ℕ) (h1 : 228 ≤ m) (h2 : m ≤ 242)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h457
  · exact absurd h3 (by decide)
  · exact h461
  · exact h463
  · exact absurd h3 (by decide)
  · exact h467
  · exact h469
  · exact absurd h3 (by decide)
  · exact h473
  · exact h475
  · exact absurd h3 (by decide)
  · exact h479
  · exact h481
  · exact absurd h3 (by decide)
  · exact h485


private theorem ap_ch243 (P : ℕ → Prop) (h487 : P 487) (h491 : P 491) (h493 : P 493) (h497 : P 497) (h499 : P 499) (h503 : P 503) (h505 : P 505) (h509 : P 509) (h511 : P 511) (h515 : P 515) (m : ℕ) (h1 : 243 ≤ m) (h2 : m ≤ 257)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h487
  · exact absurd h3 (by decide)
  · exact h491
  · exact h493
  · exact absurd h3 (by decide)
  · exact h497
  · exact h499
  · exact absurd h3 (by decide)
  · exact h503
  · exact h505
  · exact absurd h3 (by decide)
  · exact h509
  · exact h511
  · exact absurd h3 (by decide)
  · exact h515


private theorem ap_ch258 (P : ℕ → Prop) (h517 : P 517) (h521 : P 521) (h523 : P 523) (h527 : P 527) (h529 : P 529) (h533 : P 533) (h535 : P 535) (h539 : P 539) (h541 : P 541) (h545 : P 545) (m : ℕ) (h1 : 258 ≤ m) (h2 : m ≤ 272)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h517
  · exact absurd h3 (by decide)
  · exact h521
  · exact h523
  · exact absurd h3 (by decide)
  · exact h527
  · exact h529
  · exact absurd h3 (by decide)
  · exact h533
  · exact h535
  · exact absurd h3 (by decide)
  · exact h539
  · exact h541
  · exact absurd h3 (by decide)
  · exact h545


private theorem ap_ch273 (P : ℕ → Prop) (h547 : P 547) (h551 : P 551) (h553 : P 553) (h557 : P 557) (h559 : P 559) (h563 : P 563) (h565 : P 565) (h569 : P 569) (h571 : P 571) (h575 : P 575) (m : ℕ) (h1 : 273 ≤ m) (h2 : m ≤ 287)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h547
  · exact absurd h3 (by decide)
  · exact h551
  · exact h553
  · exact absurd h3 (by decide)
  · exact h557
  · exact h559
  · exact absurd h3 (by decide)
  · exact h563
  · exact h565
  · exact absurd h3 (by decide)
  · exact h569
  · exact h571
  · exact absurd h3 (by decide)
  · exact h575


private theorem ap_ch288 (P : ℕ → Prop) (h577 : P 577) (h581 : P 581) (h583 : P 583) (h587 : P 587) (h589 : P 589) (h593 : P 593) (h595 : P 595) (h599 : P 599) (h601 : P 601) (h605 : P 605) (m : ℕ) (h1 : 288 ≤ m) (h2 : m ≤ 302)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h577
  · exact absurd h3 (by decide)
  · exact h581
  · exact h583
  · exact absurd h3 (by decide)
  · exact h587
  · exact h589
  · exact absurd h3 (by decide)
  · exact h593
  · exact h595
  · exact absurd h3 (by decide)
  · exact h599
  · exact h601
  · exact absurd h3 (by decide)
  · exact h605


private theorem ap_ch303 (P : ℕ → Prop) (h607 : P 607) (m : ℕ) (h1 : 303 ≤ m) (h2 : m ≤ 304)
    (h3 : ¬ 3 ∣ 2 * m + 1) : P (2 * m + 1) := by
  interval_cases m
  · exact h607
  · exact absurd h3 (by decide)


set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hodd h3 _
  obtain ⟨m, rfl⟩ := hodd
  have hc : (153 ≤ m ∧ m ≤ 167) ∨ (168 ≤ m ∧ m ≤ 182) ∨ (183 ≤ m ∧ m ≤ 197) ∨ (198 ≤ m ∧ m ≤ 212) ∨ (213 ≤ m ∧ m ≤ 227) ∨ (228 ≤ m ∧ m ≤ 242) ∨ (243 ≤ m ∧ m ≤ 257) ∨ (258 ≤ m ∧ m ≤ 272) ∨ (273 ≤ m ∧ m ≤ 287) ∨ (288 ≤ m ∧ m ≤ 302) ∨ (303 ≤ m ∧ m ≤ 304) := by omega
  rcases hc with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact ap_ch153 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c307 ap_c311 ap_c313 ap_c317 ap_c319 ap_c323 ap_c325 ap_c329 ap_c331 ap_c335 m (by omega) (by omega) h3
  · exact ap_ch168 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c337 ap_c341 ap_c343 ap_c347 ap_c349 ap_c353 ap_c355 ap_c359 ap_c361 ap_c365 m (by omega) (by omega) h3
  · exact ap_ch183 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c367 ap_c371 ap_c373 ap_c377 ap_c379 ap_c383 ap_c385 ap_c389 ap_c391 ap_c395 m (by omega) (by omega) h3
  · exact ap_ch198 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c397 ap_c401 ap_c403 ap_c407 ap_c409 ap_c413 ap_c415 ap_c419 ap_c421 ap_c425 m (by omega) (by omega) h3
  · exact ap_ch213 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c427 ap_c431 ap_c433 ap_c437 ap_c439 ap_c443 ap_c445 ap_c449 ap_c451 ap_c455 m (by omega) (by omega) h3
  · exact ap_ch228 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c457 ap_c461 ap_c463 ap_c467 ap_c469 ap_c473 ap_c475 ap_c479 ap_c481 ap_c485 m (by omega) (by omega) h3
  · exact ap_ch243 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c487 ap_c491 ap_c493 ap_c497 ap_c499 ap_c503 ap_c505 ap_c509 ap_c511 ap_c515 m (by omega) (by omega) h3
  · exact ap_ch258 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c517 ap_c521 ap_c523 ap_c527 ap_c529 ap_c533 ap_c535 ap_c539 ap_c541 ap_c545 m (by omega) (by omega) h3
  · exact ap_ch273 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c547 ap_c551 ap_c553 ap_c557 ap_c559 ap_c563 ap_c565 ap_c569 ap_c571 ap_c575 m (by omega) (by omega) h3
  · exact ap_ch288 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c577 ap_c581 ap_c583 ap_c587 ap_c589 ap_c593 ap_c595 ap_c599 ap_c601 ap_c605 m (by omega) (by omega) h3
  · exact ap_ch303 (fun k => ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)) ap_c607 m (by omega) (by omega) h3
