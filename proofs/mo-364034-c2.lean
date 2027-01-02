import OMAStatements.S_mo_364034_c2

open OMA.S_mo_364034_c2

private theorem stepSq (p a b : Plane) (t : ℝ) :
    stewart t (dist p a ^ 2) (dist p b ^ 2) (dist a b ^ 2) =
      dist p ((1 - t) • a + t • b) ^ 2 := by
  simp only [stewart, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.dist_eq, sq_abs]
  ring

private theorem correct (F : Fin 3 → Plane) (a : OMA.S_mo_364034_c2.Expr) (p : Plane) :
    compile (sides F) a (fun i => dist p (F i) ^ 2) = dist p (point F a) ^ 2 := by
  induction a generalizing p with
  | vertex i => rfl
  | join a b t ha hb =>
    have h : (fun i => compile (sides F) a (sides F i)) =
        (fun i => dist (point F a) (F i) ^ 2) := by
      funext i
      exact (ha (F i)).trans (by rw [dist_comm])
    simp only [compile, h, ha, hb, point, stepSq]

theorem OMA.solution : type_of% @OMA.S_mo_364034_c2.main := by
  constructor
  · let F : Fin 3 → Plane := ![0, !₂[1, 0], !₂[0, 1]]
    refine ⟨F, fun p => ⟨.join (.join (.vertex 0) (.vertex 1) (2 * p 0))
      (.join (.vertex 0) (.vertex 2) (2 * p 1)) (1 / 2), ?_⟩⟩
    ext i
    fin_cases i <;> simp [point, F] <;> ring
  · intro F a b
    unfold computeSq
    have h : (fun i => compile (sides F) a (sides F i)) =
        (fun i => dist (point F a) (F i) ^ 2) := by
      funext i
      exact (correct F a (F i)).trans (by rw [dist_comm])
    rw [h, correct]
