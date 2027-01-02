import OMAStatements.S_mo_191457_c2

open Polynomial OMA.S_mo_191457_c2

private theorem posInt (x : ℝ) (hx : -1 < x) (k : ℕ) :
    0 < (qInt k).eval x := by
  simp only [qInt, eval_finsetSum, eval_pow, eval_X]
  by_cases h : 0 ≤ x
  · exact Finset.sum_pos' (fun i _ => pow_nonneg h i)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), by simp⟩
  have ha : |x| < 1 := abs_lt.mpr ⟨hx, by linarith⟩
  have hp : x ^ (k + 1) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) ha (Nat.succ_ne_zero k)
  have he := geom_sum_mul x (k + 1)
  by_contra! hn
  have := mul_nonneg_of_nonpos_of_nonpos hn (show x - 1 ≤ 0 by linarith)
  linarith

private theorem posProd (x : ℝ) (hx : -1 < x) (ks : List ℕ) :
    0 < (qProd ks).eval x := by
  induction ks with
  | nil => simp [qProd]
  | cons k ks ih =>
    change 0 < (qInt k * qProd ks).eval x
    rw [eval_mul]
    exact mul_pos (posInt x hx k) ih

theorem OMA.solution : type_of% @OMA.S_mo_191457_c2.main := by
  intro S
  constructor
  · intro h x hx
    have ht := h (qInt 1) [1] [] (by simp [qProd]) x hx
    norm_num [qInt, Finset.sum_range_succ] at ht
    change -1 < x
    linarith
  · intro h p ms ns he x hx
    have hm := posProd x (h hx) ms
    rw [← he, eval_mul] at hm
    exact pos_of_mul_pos_left hm (posProd x (h hx) ns).le
