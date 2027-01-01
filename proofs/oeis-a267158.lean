import OMAStatements.S_oeis_a267158
open OMA.S_oeis_a267158 PowerSeries Finset

def V (s : ℕ) (j : ℤ) : Bool := if 0 ≤ j ∧ j < 13 then ([1, 8188, 11, 8174, 119, 8122, 475, 7934, 1799, 6906, 6939].getD s 0).testBit j.toNat else s % 2 = 1

def N (t : ℕ) := if t < 7 then t else 7 + (t + 1) % 4

lemma st (t : ℕ) : ∀ i j : ℤ, i + j = t → state 107 t i = V (N t) j := by
  induction t with
  | zero =>
    intro i j h
    by_cases k : 0 ≤ j ∧ j < 13
    · rcases k with ⟨k,l⟩
      have : i = -j := by lia
      subst i
      interval_cases j <;> rfl
    · simp [state, V, N, k]
      omega
  | succ t g =>
    intro i j h
    rw [show N (t + 1) = if N t = 10 then 7 else N t + 1 by grind [N]]
    have l : N t < 11 := by grind [N]
    rw [state, step, g _ j (by lia), g _ (j - 1) (by lia), g _ (j - 2) (by lia)]
    generalize N t = s at *
    by_cases k : 0 ≤ j ∧ j < 15
    · rcases k with ⟨k,m⟩
      interval_cases s <;> interval_cases j <;> rfl
    · unfold V
      repeat rw [if_neg (by lia)]
      interval_cases s <;> rfl

lemma e (n : ℕ) : a n = ∑ j ∈ range (2 * n + 1), (V (N n) j).toNat := by
  unfold a onCount
  exact sum_congr rfl λ j _ ↦ by rw [st n _ j (by lia)]

lemma r (n : ℕ) (h : 7 ≤ n) : a (n + 4) = a n + 8 * (n % 2) := by
  rw [e, e, show N (n + 4) = N n by grind [N], show 2 * (n + 4) + 1 = 2 * n + 1 + 8 by lia, sum_range_add]
  congr 1
  rw [sum_congr rfl λ x _ ↦ by rw [V, if_neg (by lia)]]
  simp
  by_cases g : N n%2 = 1 <;> simp [g] <;> grind [N]

theorem OMA.solution : type_of% @OMA.S_oeis_a267158.main := by
  have q n (h : 12 < n) : (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
    have := r (n-4) (by lia)
    have := r (n-6) (by lia)
    grind
  refine ⟨q, ?_⟩
  unfold A
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 2 - X ^ 4 + X ^ 6 by ring]
  ext n
  simp [← map_ofNat C,coeff_C,mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 13
  · simp only [e]
    interval_cases n <;> decide +kernel
  · have := q n (by lia)
    qify at this
    simp (disch := omega) only [if_pos,if_neg]
    linarith
