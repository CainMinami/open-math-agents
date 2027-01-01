import OMAStatements.S_mo_159643_c2

private theorem square_le_exp (r : ℕ) (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ (2 : ℕ) r]
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159643_c2.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 4 2 ![2, 3] (by decide) (by decide)
  let r := C + 4
  let n := 2 ^ r
  have hn : 1 ≤ n := by change 0 < 2 ^ r; positivity
  -- 取 1 + 2 - 3 + 2^n，四项互异且最大公因数为 1。
  specialize hC r ![![0, 0], ![1, 0], ![0, 1], ![n, 0]]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [show 1 ≤ 2 ^ r from hn, n])
    ![1, 1, -1, 1] (by decide)
  have hz : (1 : ℤ) + (2 + (-3 + 2 ^ n)) = 2 ^ n := by ring
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, hz, pow_ne_zero] at hC
  have hb := hC.1
  norm_num [padicValNat.prime_pow] at hb
  have hs : r ^ 2 ≤ n := square_le_exp r (by unfold r; omega)
  unfold r at hs
  unfold r at hb
  nlinarith
