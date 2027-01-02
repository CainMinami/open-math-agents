import FormalConjectures.ErdosProblems.«53»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @senamakel)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos53.erdos_53.variants.upper.lean

/-!
Shorter proof with the set of all divisors of `n ^ k`, where `n` is the product of the `k` primes up to
`m = (N + 4) ^ 4`.

The number of divisors of `n ^ t` is `(t + 1) ^ k` (`D`). All sums of distinct divisors of `n ^ k` are at most
`(k + 1) ^ k * n ^ k`, and all products divide a power of `n` with exponent `k * (k + 1) ^ k` (`S`). With `n ≤ m ^ k` and
`m ≤ k ^ 4` (`P`, from `Chebyshev.pi_ge`) both numbers are at most `(k + 1) ^ (6 * k ^ 2)`.

The accepted proof uses the same kind of set, products of powers of small primes, and builds it from exponent
vectors; here `Nat.card_divisors` and `primorial` do this.
-/

open Finset Real

theorem D (n t : ℕ) (h : t ≠ 0) : #(primorial n ^ t).divisors = (t + 1) ^ n.primeCounting := by
  rw [Nat.card_divisors (pow_ne_zero _ (primorial_ne_zero n)), Nat.primeFactors_pow _ h, primeFactors_primorial, prod_congr rfl (g := fun _ => t + 1) fun p hp => ?_, prod_const, Nat.primesLE_card_eq_primeCounting]
  have ⟨a, b⟩ := Nat.mem_primesLE.1 hp
  simp [Nat.factorization_eq_one_of_squarefree (squarefree_primorial n) b (b.dvd_primorial_iff.2 a)]

theorem S (m : ℕ) (h : m ≠ 0) : #(Erdos53.sumsAndProducts (m.divisors.image (↑))) ≤ #m.divisors * m + 1 + #(m ^ #m.divisors).divisors := by
  refine (card_le_card (t := (range (#m.divisors * m + 1) ∪ (m ^ #m.divisors).divisors).image (↑)) fun x hx => ?_).trans (card_image_le.trans ((card_union_le ..).trans (by simp)))
  simp only [Erdos53.sumsAndProducts, mem_union, mem_image, mem_erase, mem_powerset] at hx
  obtain ⟨B, ⟨-, hB⟩, rfl⟩ | ⟨B, ⟨-, hB⟩, rfl⟩ := hx <;> obtain ⟨C, hC, rfl⟩ := subset_image_iff.1 hB
  · exact mem_image.2 ⟨∑ b ∈ C, b, mem_union_left _ (mem_range_succ_iff.2 ((sum_le_card_nsmul _ _ m fun b hb => Nat.divisor_le (hC hb)).trans (Nat.mul_le_mul_right m (card_le_card hC)))), by simp⟩
  · exact mem_image.2 ⟨∏ b ∈ C, b, mem_union_right _ (Nat.mem_divisors.2 ⟨(prod_dvd_prod_of_dvd _ _ fun b hb => Nat.dvd_of_mem_divisors (hC hb)).trans (by rw [prod_const]; exact pow_dvd_pow _ (card_le_card hC)), pow_ne_zero _ h⟩), by simp⟩

theorem P (m : ℕ) (h : 4 ≤ m) : m ≤ (m ^ 4).primeCounting := by
  by_contra! c
  have a := Chebyshev.pi_ge (m ^ 4)
  have h : (4 : ℝ) ≤ m := mod_cast h
  push_cast at a
  rw [div_le_iff₀ (log_pos (one_lt_pow₀ (by linarith) (by simp))), log_pow] at a
  have c : ((m ^ 4).primeCounting : ℝ) ≤ m := mod_cast c.le
  have b := log_le_log (by positivity) (by nlinarith [pow_pos (by linarith : (0 : ℝ) < m) 3] : (m : ℝ) ^ 4 + 1 ≤ (m + 1) ^ 4)
  rw [log_pow] at b
  push_cast at a b
  have d := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m + 1)
  have e := mul_le_mul c (log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)) (log_nonneg (by linarith)) (by linarith)
  have f := mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : (0 : ℝ) ≤ m ^ 4)
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (16 : ℝ) ≤ m ^ 2) (sq_nonneg (m : ℝ))]

theorem OMA.solution : type_of% @Erdos53.erdos_53.variants.upper := by
  refine ⟨12, by simp, fun N => ?_⟩
  have h := P (N + 4) (by omega)
  have a : primorial ((N + 4) ^ 4) ≤ _ := prod_le_pow_card (Nat.primesLE _) (fun p => p) _ fun p hp => (Nat.mem_primesLE.1 hp).1
  rw [Nat.primesLE_card_eq_primeCounting] at a
  have d t := D ((N + 4) ^ 4) t
  have s t := S _ (pow_ne_zero t (primorial_ne_zero ((N + 4) ^ 4)))
  have i := Nat.pow_le_pow_left h 4
  generalize ((N + 4) ^ 4).primeCounting = k, primorial ((N + 4) ^ 4) = n at *
  generalize (N + 4) ^ 4 = m at *
  have s := s k
  rw [← pow_mul, d k (by omega), d _ (Nat.mul_ne_zero (by omega) (by positivity))] at s
  refine ⟨(n ^ k).divisors.image (↑), ?_, ?_⟩ <;> rw [card_image_of_injective _ Nat.cast_injective, d k (by omega)]
  · exact (by omega : N ≤ k + 1).trans (Nat.le_self_pow (by omega) _)
  have q {i j} (h : i ≤ j) := Nat.pow_le_pow_right k.succ_pos h
  have b : (k + 1) ^ k * n ^ k ≤ (k + 1) ^ (5 * (k * k)) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.trans (Nat.pow_le_pow_left (i.trans (Nat.pow_le_pow_left k.le_succ 4)) k)) k)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact q (by nlinarith)
  have c : (k * (k + 1) ^ k + 1) ^ k ≤ (k + 1) ^ (5 * (k * k)) := by
    refine (Nat.pow_le_pow_left (by have := Nat.pow_pos (n := k) k.succ_pos; rw [pow_succ]; linarith : _ ≤ (k + 1) ^ (k + 1)) k).trans ?_
    rw [← pow_mul]
    exact q (by nlinarith)
  have e := q (by nlinarith : 1 ≤ k * k)
  have f := q (by nlinarith : 0 ≤ 5 * (k * k))
  have r : #(Erdos53.sumsAndProducts ((n ^ k).divisors.image (↑))) ≤ (k + 1) ^ (6 * (k * k)) := by
    rw [(by ring : 6 * (k * k) = 5 * (k * k) + k * k), pow_add]
    nlinarith
  refine (Nat.cast_le.2 r).trans ?_
  have l : (5 : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : 5 ≤ k + 1)
  have x : 1 < log (k + 1) := (lt_log_iff_exp_lt (by linarith)).2 (by linarith [exp_one_lt_d9])
  have y : log (k * log (k + 1)) ≤ 2 * log (k + 1) := by
    rw [log_mul (by linarith) (by linarith)]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < log (k + 1 : ℝ)), log_le_log (by linarith) (by linarith : (k : ℝ) ≤ k + 1)]
  push_cast
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_pow, le_div_iff₀ (log_pos (by nlinarith))]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left y (by positivity : (0 : ℝ) ≤ 6 * (k * k) * log (k + 1))]
