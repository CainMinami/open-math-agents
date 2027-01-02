import OMAStatements.S_mo_242940_c2

open OMA.S_mo_242940_c2

private theorem product_entry (n m : ℕ) (i : Fin (n+1)) :
    (((List.range m).reverse.map (fun r => transfer n (r+1))).prod) i 0 =
      (count m i.val : ℤ) := by
  induction m generalizing i with
  | zero =>
    simp [Matrix.one_apply, count]
  | succ m ih =>
    let j : Fin (n+1) := ⟨i.val - (m+1), by omega⟩
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, Matrix.mul_apply, ih, transfer, add_mul, Finset.sum_add_distrib]
    have hj (a : Fin (n+1)) : a.val = i.val - (m+1) ↔ a = j :=
      by change a.val = j.val ↔ a = j
         exact Fin.ext_iff.symm
    by_cases h : i.val ≤ cutoff (m+1) <;> by_cases g : m+1 ≤ i.val <;>
      simp [h, g, hj, count, ite_mul, j]

private theorem value (n m : ℕ) : entry n m = (count m n : ℤ) :=
  product_entry n m (Fin.last n)

private theorem stable (m n : ℕ) (h : n ≤ m) : count (m+1) n = count m n := by
  have hc : n ≤ cutoff (m+1) := by
    unfold cutoff
    rw [Nat.choose_two_right]
    have : 4*m ≤ (m+1)*m + 2 := by
      by_cases hm : 2 ≤ m
      · nlinarith [Nat.mul_le_mul hm (show 1 ≤ m by omega)]
      · interval_cases m <;> decide
    simp only [Nat.add_sub_cancel]
    omega
  simp [count, hc, show ¬ m+1 ≤ n by omega]

theorem OMA.solution : type_of% @OMA.S_mo_242940_c2.main := by
  intro n
  ext m
  rw [mul_sub, mul_one, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_mk]
  cases m with
  | zero =>
    simp [numerator, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, value]
  | succ m =>
    have shift (f : PowerSeries ℤ) :
        PowerSeries.coeff (m+1) (f * PowerSeries.X) = PowerSeries.coeff m f := by
      simp
    rw [shift, PowerSeries.coeff_mk]
    by_cases h : m < n
    · simp [numerator, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, value, h]
    · simp [numerator, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, value, h,
        stable m n (by omega)]
