import OMAStatements.S_mo_91232_c2

open OMA.S_mo_91232_c2

private theorem hd (n : ℕ) (x : ℂ) :
    HasDerivAt (H n) (2 * x * H n x - H (n+1) x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [H, mul_one, sub_self]
    exact hasDerivAt_const x (1 : ℂ)
  | one =>
    convert (hasDerivAt_id' x).const_mul (2 : ℂ) using 1 <;> try rfl
    · simp [H]
  | more n h g =>
    have d := (((hasDerivAt_id' x).const_mul (2 : ℂ)).mul g).sub
      (h.const_mul (2 * (n + 1 : ℂ)))
    convert d using 1 <;> try rfl
    · rw [show H (n+2+1) x = 2*x*H (n+2) x - 2*((↑(n+1) : ℂ)+1)*H (n+1) x from H.eq_3 _ _,
          H.eq_3 (n := n)]
      push_cast
      ring

private theorem diffK (n : ℕ) (z x y : ℂ) :
    DifferentiableAt ℂ (fun t => kernel n z t y) x := by
  unfold kernel
  apply DifferentiableAt.fun_sum
  intro k _
  exact ((((hd k x).const_mul (z^k)).mul_const (H k y)).div_const _).differentiableAt

theorem OMA.solution : type_of% @OMA.S_mo_91232_c2.main := by
  intro n z x y
  induction n with
  | zero =>
    simp [kernel, H]
    <;> ring
  | succ n ih =>
    have e : (fun t => kernel (n+1) z t y) = fun t => kernel n z t y +
        z^(n+1) * H (n+1) t * H (n+1) y / (2^(n+1) * ((n+1).factorial : ℂ)) := by
      funext t
      exact Finset.sum_range_succ _ _
    have d := ((diffK n z x y).hasDerivAt.fun_add
      ((((hd (n+1) x).const_mul (z^(n+1))).mul_const (H (n+1) y)).div_const
        (2^(n+1) * ((n+1).factorial : ℂ))))
    rw [congrFun e x, e, d.deriv, mul_add, mul_add (z^2 - 1), add_sub_add_comm, ih]
    rw [H.eq_3 (n := n) x, H.eq_3 (n := n) y, Nat.factorial_succ, pow_succ z n, pow_succ (2 : ℂ) n]
    push_cast
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
