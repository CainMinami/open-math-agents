import OMAStatements.S_mo_377728_c2

open OMA.S_mo_377728_c2

theorem OMA.solution : type_of% @OMA.S_mo_377728_c2.main := by
  let L : E2 →ₗ[ℝ] E3 :=
    { toFun := fun x => !₂[x 0, x 1, 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro a x
        ext i
        fin_cases i <;> simp }
  let F := L.toContinuousLinearMap
  let N : E2 → E3 := fun _ => EuclideanSpace.single 2 1
  have hinner (u v : E2) : inner ℝ (F u) (F v) = inner ℝ u v := by
    simp [F, L, PiLp.inner_apply, Fin.sum_univ_succ]
  have hiso : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← Real.sqrt_sq (norm_nonneg (F (x - y))),
      ← Real.sqrt_sq (norm_nonneg (x - y)), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner]
  have flat (p u v : E2) : second F N p u v = 0 := by
    simp [second, N]
  refine ⟨F, N, F.contDiff, contDiff_const, hiso.injective, hiso, ?_, ?_, ?_, ?_, flat, ?_⟩
  · intro p u v
    simpa only [F.fderiv] using hinner u v
  · intro p
    simp [N]
  · intro p u
    rw [F.fderiv]
    simp [N, F, L, PiLp.inner_apply]
  · intro p
    simp [flat]
  · intro p r hr
    let q : E2 := EuclideanSpace.single 0 (r / 2) + p
    have hd : dist q p = r / 2 := by
      rw [dist_eq_norm]
      simp [q, hr.le]
    exact ⟨q, dist_pos.mp (by rw [hd]; exact half_pos hr),
      hd.trans_lt (half_lt_self hr), flat q⟩
