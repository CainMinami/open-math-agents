import OMAStatements.S_mo_360289_c2

namespace OMA.S_mo_360289_c2

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def Bound (X : Mat) (r : ℝ) : Prop := ∀ i j, ‖X i j‖ ≤ r

private theorem plusB {X Y : Mat} {r s : ℝ} (h : Bound X r) (k : Bound Y s) :
    Bound (X + Y) (r + s) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (k i j))

private theorem timesB {X Y : Mat} {r s : ℝ} (h : Bound X r) (k : Bound Y s) :
    Bound (X * Y) (2 * r * s) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [norm_mul]
    exact mul_le_mul (h _ _) (k _ _) (norm_nonneg _) ((norm_nonneg _).trans (h 0 0))

private theorem estimate (z : ℂ) (q : ℝ × ℝ) (hq : 0 ≤ q.2) (l : List (ℝ × ℝ)) :
    let b := scale z q
    let t := (l.map fun p => 2 * (b + deviation p q)).prod
    let X := (l.map (A z)).prod
    Bound X t ∧ Bound (X - A z q ^ l.length) (t - (2 * b) ^ l.length) := by
  have hb : Bound (A z q) (scale z q) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, scale, abs_of_nonneg hq]
  induction l with
  | nil =>
    simp [Bound, Matrix.one_apply]
  | cons p l ih =>
    have hd : Bound (A z p - A z q) (deviation p q) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [A, deviation, ← Complex.ofReal_sub]
      right
      rw [show -(p.2 : ℂ) + (q.2 : ℂ) = -((p.2 : ℂ) - (q.2 : ℂ)) by ring,
        norm_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ha := plusB hb hd
    rw [show A z q + (A z p - A z q) = A z p by abel] at ha
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    refine ⟨timesB ha ih.1, ?_⟩
    have he := plusB (timesB hd ih.1) (timesB hb ih.2)
    rw [sub_mul, mul_sub, sub_add_sub_cancel] at he
    convert he using 1
    ring

end OMA.S_mo_360289_c2

open OMA.S_mo_360289_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_360289_c2.main := by
  intro z _ _ l _ q _ hq
  have h := (estimate z q hq l).2
  rw [← Matrix.trace_sub, Matrix.trace, Fin.sum_univ_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 0 0) (h 1 1))
