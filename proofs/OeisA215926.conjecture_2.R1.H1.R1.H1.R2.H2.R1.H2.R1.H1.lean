import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Source: https://oeis.org/A215926 (Michel Marcus, second conjecture).
-- Credit: @desenyon, @VestigeClub, @dogaozden and @walterreade
-- for the reductions through https://lefttosolve.com/r/160225.
-- Local congruences from @dogaozden's R2, restricted to 300 < b ≤ 600.
-- The preceding interval was proved by @TurtlesMaster1 via prime powers.
-- Here the local congruence alone fails for at least one prime at each odd b.
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Exclude the r-part before forming the divisor sum of the square.
private def restSum (b r : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors.erase r, ∑ i ∈ range (2 * b.primeFactorsList.count p + 1), p ^ i

private lemma restSum_eq (b r : ℕ) (hb : b ≠ 0) :
    σ 1 (b ^ 2 / r ^ (b ^ 2).factorization r) = restSum b r := by
  have hs : (ordCompl[r] (b ^ 2)).primeFactors = b.primeFactors.erase r := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
      Nat.support_factorization, Nat.primeFactors_pow b (by decide : 2 ≠ 0)]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (Nat.ordCompl_pos r (pow_ne_zero 2 hb)).ne', hs]
  unfold restSum
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Finset.mem_erase.mp hp).1,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.primeFactorsList_count_eq]
  simp only [mul_one]

private def failsAtSomePrime (b : ℕ) : Bool :=
  b.primeFactorsList.any fun r => decide (¬ r ∣ restSum b r + 1)

private def row (i : ℕ) : Bool :=
  (List.range 15).all fun j => failsAtSomePrime (301 + 2 * (15 * i + j))

private theorem row0 : row 0 = true := by decide +kernel
private theorem row1 : row 1 = true := by decide +kernel
private theorem row2 : row 2 = true := by decide +kernel
private theorem row3 : row 3 = true := by decide +kernel
private theorem row4 : row 4 = true := by decide +kernel
private theorem row5 : row 5 = true := by decide +kernel
private theorem row6 : row 6 = true := by decide +kernel
private theorem row7 : row 7 = true := by decide +kernel
private theorem row8 : row 8 = true := by decide +kernel
private theorem row9 : row 9 = true := by decide +kernel

private theorem fails (b : ℕ) (lo : 300 < b) (hi : b ≤ 600) (ho : Odd b) :
    failsAtSomePrime b = true := by
  have cert : ([0,1,2,3,4,5,6,7,8,9] : List ℕ).all row = true := by
    simp only [List.all_cons, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9,
      Bool.true_and, List.all_nil]
  rw [← show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide] at cert
  obtain ⟨j, hj⟩ := ho
  let k := j - 150
  have hk : k < 150 := by dsimp [k]; omega
  have hr := List.all_eq_true.1 cert (k / 15) (List.mem_range.2 (by omega))
  unfold row at hr
  have h := List.all_eq_true.1 hr (k % 15) (List.mem_range.2 (by omega))
  rw [Nat.div_add_mod k 15, show 301 + 2 * k = b by dsimp [k]; omega] at h
  exact h

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro b lo hi ho _ _ hlocal
  have h := fails b lo hi ho
  unfold failsAtSomePrime at h
  obtain ⟨r, hr, hbad⟩ := List.any_eq_true.1 h
  have hd := hlocal r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)
  rw [restSum_eq b r (by omega)] at hd
  exact (of_decide_eq_true hbad hd).elim
