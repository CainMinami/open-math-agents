import OMAStatements.S_mo_344573_c2
open Complex Finset OMA.S_mo_344573_c2

private lemma evaluate (n : ℕ) (q : ℂ) (hq : q ≠ 0) :
    ∑ p ∈ Icc (-(n : ℤ)) (n : ℤ), q ^ p = kernel n q := by
  calc
    _ = q ^ (-(n : ℤ)) * ∑ k ∈ range (2*n+1), q ^ k := by
      rw [mul_sum]
      symm
      refine sum_bij (fun k _ => -(n : ℤ) + k) ?_ ?_ ?_ ?_
      · simp only [mem_range, mem_Icc]
        intros
        omega
      · intros
        omega
      · intro p hp
        rw [mem_Icc] at hp
        exact ⟨(p+n).toNat, mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [zpow_add₀ hq, zpow_natCast]
    _ = _ := by
      by_cases h : q = 1
      · subst q
        simp [kernel]
      · rw [geom_sum_eq h, kernel, if_neg h, mul_div_assoc]

private lemma wave (p : ℤ) (b c : ℝ) :
    (Real.sin ((p : ℝ) * b + c) : ℂ) =
      ∑ s : Bool, ((if s then (1 : ℂ) else -1) * mode c s / (2 * I)) *
        mode b s ^ p := by
  rw [Fintype.sum_bool, ofReal_sin]
  simp only [mode, if_true, Bool.false_eq_true, if_false, ← exp_int_mul,
    ofReal_add, ofReal_mul, ofReal_intCast, Complex.sin]
  simp only [neg_add, add_mul, neg_mul, mul_assoc, exp_add, mul_neg]
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_344573_c2.main := by
  intro N n _ b c
  simp only [ofReal_sum, ofReal_prod, wave, prod_univ_sum]
  rw [sum_comm]
  refine sum_congr ?_ ?_
  · ext
    simp
  · intro σ _
    simp only [prod_mul_distrib, prod_zpow]
    rw [← mul_sum, evaluate]
    exact prod_ne_zero_iff.mpr fun j _ => exp_ne_zero _
