import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA2426.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- Odd n from 304 through 606 with two distinct prime factors fail the base-p digit
-- product hypothesis, except n = 325. For that value, a(325) = 38741 mod 325^2.

namespace TrinomialBand

private def bin (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

private def partialSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSum n k + bin n (2 * k) * bin (2 * k) k

private theorem partial_eq (n j : ℕ) (h : j ≤ n / 2 + 1) :
    partialSum n j =
      ∑ k ∈ Finset.range j, n.choose (2 * k) * (2 * k).choose k := by
  induction j with
  | zero => simp [partialSum]
  | succ j ih =>
    rw [partialSum, Finset.sum_range_succ, ih (by omega),
      Nat.choose_eq_factorial_div_factorial (by omega : 2 * j ≤ n),
      Nat.choose_eq_factorial_div_factorial (by omega : j ≤ 2 * j)]
    rfl

set_option maxHeartbeats 8000000 in
private theorem partial_mod :
    partialSum 325 (325 / 2 + 1) % (325 ^ 2) = 38741 := by
  decide +kernel

theorem mod_ne : ¬ OeisA2426.a 325 ≡ 1 [MOD 325 ^ 2] := by
  intro h
  have heq : partialSum 325 (325 / 2 + 1) = OeisA2426.a 325 := by
    simpa [OeisA2426.a] using partial_eq 325 (325 / 2 + 1) le_rfl
  rw [Nat.ModEq, ← heq, partial_mod] at h
  norm_num at h

end TrinomialBand

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hnt hodd hL
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 152 ≤ k := by omega
  have hk2 : k ≤ 302 := by omega
  interval_cases k <;> first | (simp [Nat.primeFactors, -Nat.toFinset_factors] at hnt; done) | (refine absurd (hL 3 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 5 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 7 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 11 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 13 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 17 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 19 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 31 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 37 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 47 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 67 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 79 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 109 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (rw [show (2 * 162 + 1) = 325 by norm_num]; exact TrinomialBand.mod_ne)

