import OMAStatements.S_oeis_a191997_c2
import Mathlib

-- Upstream: lefttosolve statements/oeis-a191997-c2.lean (declaration OMA.S_oeis_a191997_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Enumerate the primes as k ↦ nth Prime k (a bijection ℕ ≃ Nat.Primes). The k-th prime
-- is at least k + 2, so the k-th factor differs from 1 by at most 1/(k+1)^2, which is summable;
-- hence the product is multipliable and is the limit of its partial products over range n. The
-- factor at the prime 2 is 1, so the product over j = 2..n is the product over range n.

namespace W78a191997

open OMA.S_oeis_a191997_c2 Filter Topology

noncomputable def g (p : ℕ) : ℝ := if p = 2 then 1 else 1 - (1 / ((p : ℝ) - 1)) ^ 2

noncomputable def f (k : ℕ) : ℝ := g (Nat.nth Nat.Prime k)

noncomputable def e : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun k => ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩)
    ⟨fun _ _ h => Nat.nth_injective Nat.infinite_setOfPred_prime (congrArg Subtype.val h),
     fun p => ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count p.2)⟩⟩

lemma f_zero : f 0 = 1 := by simp [f, g, Nat.nth_prime_zero_eq_two]

lemma f_of_pos (k : ℕ) (hk : 1 ≤ k) :
    f k = 1 - (1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2 := by
  have h := Nat.add_two_le_nth_prime k
  have hne : Nat.nth Nat.Prime k ≠ 2 := by omega
  simp [f, g, hne]

lemma bound (k : ℕ) : |f k - 1| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [f_zero]; simp
  · rw [f_of_pos k hk]
    have h := Nat.add_two_le_nth_prime k
    have h' : (k : ℝ) + 2 ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast h
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ (Nat.nth Nat.Prime k : ℝ) - 1 := by linarith
    rw [show 1 - (1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2 - 1
        = -((1 / ((Nat.nth Nat.Prime k : ℝ) - 1)) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity), div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le hle 2)

lemma summ : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa [Nat.cast_add, Nat.cast_one] using this

lemma mult : Multipliable f := by
  have hs : Summable (fun k => f k - 1) :=
    summ.of_norm_bounded (fun k => by simpa [Real.norm_eq_abs] using bound k)
  simpa using Real.multipliable_one_add_of_summable hs

lemma partial_eq (n : ℕ) :
    ∏ j ∈ Finset.Icc 2 n, (1 - (1 / ((prime j : ℝ) - 1)) ^ 2) = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f_zero]
    · rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih, f_of_pos n hn]
      simp [prime]

lemma const_eq : twinPrimeConstant = 2 * ∏' k, f k := by
  rw [twinPrimeConstant]
  congr 1
  exact (Equiv.tprod_eq e (fun p : Nat.Primes => g (p : ℕ))).symm

end W78a191997

open W78a191997 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191997_c2.main := by
  have h := (mult.tendsto_prod_tprod_nat).const_mul 2
  rw [const_eq]
  have hfun : OMA.S_oeis_a191997_c2.partialProduct =
      fun n => 2 * ∏ k ∈ Finset.range n, f k := by
    funext n; rw [OMA.S_oeis_a191997_c2.partialProduct, partial_eq]
  rw [hfun]
  exact h
