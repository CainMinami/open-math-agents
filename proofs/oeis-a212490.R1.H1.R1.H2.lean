import OMAReductions.R_oeis_a212490_R1_H1_R1
import Mathlib



private lemma perfect_from_prime (i q : ℕ) (hq : q.Prime) (he : q+1 = 2^(i+2)) :
    Nat.Perfect (2^(i+1)*q) := by
  have ho : Odd q := by
    rw [pow_succ] at he
    exact ⟨2^(i+1)-1, by omega⟩
  have hc := (Nat.coprime_two_left.mpr ho).pow_left (i+1)
  have hgeo (k : ℕ) : (∑ j ∈ Finset.range (k+1), 2^(j*1)) + 1 = 2^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_one, pow_succ 2 (k+1)]
      omega
  have hsum : ArithmeticFunction.sigma 1 (2^(i+1)) = q := by
    rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
    exact Nat.add_right_cancel ((hgeo (i+1)).trans he.symm)
  have hsingle : ArithmeticFunction.sigma 1 q = 2^(i+2) := by
    rw [← he]
    simpa [Finset.sum_range_succ, add_comm] using
      (ArithmeticFunction.sigma_apply_prime_pow (k:=1) (i:=1) hq)
  have hpos := hq.pos
  apply (Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity)).mpr
  have hval (n : ℕ) : (∑ d ∈ n.divisors, d) = ArithmeticFunction.sigma 1 n := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hval, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    hsum, hsingle]
  ring

theorem OMA.solution : OMA.R_oeis_a212490_R1_H1_R1.H2 := perfect_from_prime
