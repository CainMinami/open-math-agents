import OMAStatements.S_oeis_a267153
-- Adapted from @Cameron-Lyons' Rule 107 invariant in PR #261864.
-- Source: https://github.com/Cameron-Lyons/open-math-agents/blob/ac5274c7f56d34dfa4cd9ea5d9851b05478aab92/proofs/oeis-a267158.lean
-- Apache License 2.0. Here each digit is weighted by its power of ten.
open OMA.S_oeis_a267153 PowerSeries Finset

def V (s : ℕ) (j : ℤ) : Bool := if 0 ≤ j ∧ j < 13 then ([1, 8188, 11, 8174, 119, 8122, 475, 7934, 1799, 6906, 6939].getD s 0).testBit j.toNat else s % 2 = 1

def N (t : ℕ) := if t < 7 then t else 7 + (t + 1) % 4

lemma st (t : ℕ) : ∀ i j : ℤ, i + j = t → state 107 t i = V (N t) j := by
  induction t with
  | zero =>
    intro i j h
    by_cases k : 0 ≤ j ∧ j < 13
    · rcases k with ⟨k,l⟩
      rw [show i = -j by lia]
      interval_cases j <;> rfl
    · simp [state, V, N, k]
      lia
  | succ t g =>
    intro i j h
    rw [show N (t + 1) = if N t = 10 then 7 else N t + 1 by grind [N]]
    have : N t < 11 := by grind [N]
    rw [state, step, g _ j (by lia), g _ (j - 1) (by lia), g _ (j - 2) (by lia)]
    generalize N t = s at *
    by_cases k : 0 ≤ j ∧ j < 15
    · rcases k with ⟨k,m⟩
      interval_cases s <;> interval_cases j <;> rfl
    · unfold V
      repeat rw [if_neg (by lia)]
      interval_cases s <;> rfl

lemma e n : a n = ∑ j ∈ range (2*n+1), (V (N n) j).toNat * 10^j := by
  unfold a rowDigits
  exact sum_congr rfl λ j _ ↦ by rw [st n _ j (by lia)]

def extra p := ∑ j ∈ range 8, (decide (p = 1)).toNat * 10^j

lemma r n (h : 7 ≤ n) :
    a (n+4) = a n + 10^(2*n+1) * extra (n%2) := by
  rw [e, e, show N (n+4) = N n by grind [N],
    show 2*(n+4)+1 = 2*n+1+8 by lia, sum_range_add, extra, mul_sum]
  congr 1
  refine sum_congr rfl λ j _ ↦ ?_
  rw [V, if_neg (by lia), show N n % 2 = n % 2 by grind [N], pow_add]
  ring

lemma q n (h : 12 < n) :
    (a n : ℤ) = 10000 * a (n-2) + a (n-4) - 10000 * a (n-6) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 13 ≤ n from h)
  have b := r (m+7) (by lia)
  have c := r (m+9) (by lia)
  rw [show 2*(m+9)+1=2*(m+7)+1+4 by lia, pow_add,
    show (m+9)%2 = (m+7)%2 by lia] at c
  zify at b c
  simp [Nat.reduceSubDiff]
  linear_combination c - 10000*b

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267153.main := by
  refine ⟨q, ?_⟩
  unfold A
  rw [eq_mul_inv_iff_mul_eq (by simp),
    show ((1-X)*(1+X)*(1-100*X)*(1+100*X)*(1+X^2) : ℚ⟦X⟧) =
      1 - 10000*X^2 - X^4 + 10000*X^6 by ring]
  ext n
  simp [← map_ofNat C, mul_add, mul_sub, mul_one, ← mul_assoc, map_sub, map_add,
    coeff_mul_X_pow', coeff_C_mul, coeff_mul_C, coeff_one, coeff_C, coeff_X]
  by_cases h : n < 13
  · simp only [e]
    interval_cases n <;> decide +kernel
  · have := q n (by lia)
    qify at this
    simp (disch := lia) only [if_pos,if_neg]
    linarith
