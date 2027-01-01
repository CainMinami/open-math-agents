import OMAStatements.S_mo_245331_c2

open OMA.S_mo_245331_c2

private theorem splitClass {A : Type} [Ring A] (x : Mat A 2 1) (y : Mat A 1 2)
    (hy : y * x = 1) :
    ∃ h : x * y * (x * y) = x * y, kClass (x * y) h = unitClass A := by
  have h : x * y * (x * y) = x * y := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc x y x, hy, Matrix.mul_one]
  have k : y * x * (y * x) = y * x := by rw [hy, one_mul]
  refine ⟨h, ?_⟩
  have e : kClass (x * y) h = kClass (y * x) k := by
    symm
    apply QuotientAddGroup.eq.mpr
    rw [add_comm, ← sub_eq_add_neg]
    exact AddSubgroup.subset_closure (Or.inl ⟨2, 1, x, y, h, k, rfl⟩)
  rw [e]
  simp only [hy, unitClass]

theorem OMA.solution : type_of% @OMA.S_mo_245331_c2.main := by
  intro A inst a u b
  have hl : b * (a * star a + 1) = 1 := u.unit.inv_mul
  have hr : (a * star a + 1) * b = 1 := u.unit.mul_inv
  have sb : star b = b := by
    apply left_inv_eq_right_inv _ hr
    simpa using congrArg star hr
  let d := 1 - star a * b * a
  have ds : d * star a = star a * b := by
    calc
      _ = star a * b + star a * (1 - b * (a * star a + 1)) := by
        dsimp [d]
        noncomm_ring
      _ = _ := by rw [hl, sub_self, mul_zero, add_zero]
  have dl : d * (star a * a + 1) = 1 := by
    rw [mul_add, ← mul_assoc, ds, mul_one]
    exact add_sub_cancel _ _
  have commuteTop : a * star a * b = b * (a * star a) := by
    rw [add_mul, one_mul] at hr
    rw [mul_add, mul_one] at hl
    exact add_right_cancel (hr.trans hl.symm)
  have self : (graph a b).conjTranspose = graph a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [graph, Matrix.conjTranspose_apply, star_mul, sb, ← mul_assoc, commuteTop]
  let x : Mat A 2 1 := !![b * a; d]
  let y : Mat A 1 2 := !![star a, 1]
  have yx : y * x = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [x, y, Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc, d]
  have xy : x * y = graph a b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x, y, Matrix.mul_apply, graph, ds, ← mul_assoc] <;> rfl
  have g := splitClass x y yx
  rw [xy] at g
  obtain ⟨hg, kg⟩ := g
  have same (e : d = b) : beta a b = graph a b := by
    have c : b * star a = star a * b := e ▸ ds
    unfold beta graph
    rw [c, show 1 - star a * b * a = b from e]
  have necessary (h : beta a b * beta a b = beta a b) : d = b := by
    have t := congrArg (fun p : Mat A 2 2 => p 1 1) h
    simp [beta, Matrix.mul_apply, Fin.sum_univ_two] at t
    have s : star a * b * a + b = 1 := by
      calc
        _ = (a * star a + 1) * (b * (star a * b * a + b)) := by
          rw [← mul_assoc, hr, one_mul]
        _ = 1 := by rw [mul_add b, ← mul_assoc, ← mul_assoc, mul_assoc (b * star a) b a, t, hr]
    exact sub_eq_of_eq_add (by rw [add_comm, s])
  refine ⟨⟨?_, ?_⟩, ?_, hg, self, kg⟩
  · intro h
    rw [necessary h] at dl
    have e : a * star a + 1 = star a * a + 1 := left_inv_eq_right_inv hr dl
    exact add_right_cancel e
  · intro hn
    rw [hn] at hr
    rw [same (left_inv_eq_right_inv dl hr)]
    exact hg
  · intro h
    have eq := same (necessary h)
    refine ⟨eq, ?_⟩
    revert h
    rw [eq]
    exact fun _ => kg
