import OMAStatements.S_oeis_a267888

/-!
# A267888: the rows of Rule 237, read in base 2

From row 2 on, every cell is ON (and every cell outside the row is ON). Row `n + 1` is
therefore row `n` followed by two ON cells, so `a (n + 3) = 4 * a (n + 2) + 3`.
-/

open OMA.S_oeis_a267888 PowerSeries Finset

lemma eca_iff : ∀ l c r : Bool, eca 237 l c r = true ↔ ¬(¬c ∧ (l ∧ ¬r ∨ ¬l ∧ r)) := by decide

lemma state_iff (t : ℕ) (h : 2 ≤ t) (i : ℤ) : state t i = true := by
  induction t,h using Nat.le_induction generalizing i with
  | base => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t h ih => rw [state, ih, ih, ih]; rfl

-- A reflected geometric sum counts the all-ones row.
lemma ones (n : ℕ) (h : 2 ≤ n) : (a n : ℤ) = 2^(2*n+1)-1 := by
  have e := sum_range_reflect (fun k => (2:ℕ)^k) (2*n+1)
  simp only [Nat.add_sub_cancel] at e
  simp [a,state_iff n h,e,Nat.geomSum_eq,Nat.one_le_two_pow]

theorem OMA.solution : type_of% @OMA.S_oeis_a267888.main := by
  have P (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp (disch := omega) only [ones,Nat.add_sub_assoc,Nat.reduceSub,mul_add,pow_add]
    ring
  refine ⟨P, ?_⟩
  have e (B : ℤ⟦X⟧) : B * ((1 - X) * (1 - 4 * X)) =
      B - C 5 * B * X ^ 1 + C 4 * B * X ^ 2 := by simp only [map_ofNat]; ring
  rw [e, show (1 - 3 * X + 25 * X ^ 2 - 20 * X ^ 3 : ℤ⟦X⟧) =
    1 - C 3 * X ^ 1 + C 25 * X ^ 2 - C 20 * X ^ 3 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
  obtain h | h := lt_or_ge n 4
  · interval_cases n <;> decide +kernel
  · split_ifs <;> first | omega | linarith [P n (by omega)]
