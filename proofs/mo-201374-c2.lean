import OMAStatements.S_mo_201374_c2
open OMA.S_mo_201374_c2

private theorem sliceDeriv (a d z x : ℝ) (hd : 0 < d) :
    HasDerivAt (fun t => z * ((t-a) / Real.sqrt ((t-a)^2+d)) / d)
      (z / Real.sqrt ((x-a)^2+d) ^ 3) x := by
  have h : 0 < (x-a)^2+d := by positivity
  have hs := Real.sqrt_pos.2 h
  have ht : HasDerivAt (fun t : ℝ => t-a) 1 x := (hasDerivAt_id' x).sub_const a
  have hu := (((ht.pow 2).add_const d).sqrt h.ne')
  convert (((ht.div hu hs.ne').const_mul z).div_const d) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp
  have he := Real.sq_sqrt h.le
  grind

private theorem evaluate (p : Eye) (hp : p 2 ≠ 0) (b : ℝ) (l r : ℝ → ℝ) :
    omega p b l r = strip p b l r := by
  unfold omega strip
  rw [if_neg hp]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [add_assoc]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := edge p y)
  · intro x _
    exact sliceDeriv (p 0) ((y-p 1)^2+(p 2)^2) |p 2| x (by positivity)
  · apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const
    · fun_prop
    · intro x
      positivity

theorem OMA.solution : type_of% @OMA.S_mo_201374_c2.main := by
  intro q hq R b w g _ _ _ _ L U p
  by_cases hp : p 2 = 0
  · simp [omega, hp, hq.ne]
  · simp only [evaluate p hp, hp, ne_eq, not_false_eq_true, true_and, iff_self, and_self]
