import OMAStatements.S_mo_236278_c2

open OMA.S_mo_236278_c2 Set

theorem OMA.solution : type_of% @OMA.S_mo_236278_c2.main := by
  refine ⟨analyticOnNhd_id, ?_, ?_⟩
  · intro n x
    change deriv ((fun y : ℝ => y) ^ (n + 1)) x * x = _
    rw [((hasDerivAt_id' x).pow (n + 1)).deriv, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  rintro ⟨T, hzero, hadd, hc, hg⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖T 1‖
  let a : ℝ := n + 1
  let e : E := lp.single (E := fun _ : ℕ => ℝ) 2 n 1
  have he : e ≠ 0 := by
    intro h
    have hh : e n = 1 := lp.single_apply_self _ _ _
    rw [h] at hh
    exact zero_ne_one (α := ℝ) hh
  have hgraph : carleman e (a • e) := by
    intro k
    change a * e k = _
    by_cases hk : k = n
    · subst k; rfl
    · simp [e, lp.single_apply, hk]
  have hd := (hg _ _).mp hgraph
  have horbit (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => T s e) (a • T t e) (Ici t) t := by
    have hd' : HasDerivWithinAt (fun s => T s e) (a • e) (Ici 0) (t - t) := by
      rwa [sub_self]
    have hs := hd'.scomp t (h := fun s : ℝ => s - t) ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
      (s := Ici t) (by intro s hs; change 0 ≤ s - t; exact sub_nonneg.mpr (show t ≤ s from hs))
    have hu := (T t).hasFDerivAt.comp_hasDerivWithinAt t hs
    simp only [one_smul, map_smul, Function.comp_def] at hu
    apply hu.congr
    · intro s hs
      rw [← hadd t (s - t) ht (sub_nonneg.mpr hs), show t + (s - t) = s by ring]
    · simp [hzero]
  let F : ℝ → E := fun t => Real.exp (-a * t) • T t e
  have hF : ContinuousOn F (Icc 0 1) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * t))).continuousOn.smul
      ((hc e).mono Icc_subset_Ici_self)
  have hD : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt F (0 : E) (Ici t) t := by
    intro t ht
    have h := (((hasDerivAt_id' t).const_mul (-a)).exp.hasDerivWithinAt).smul
      (horbit t ht.1)
    simpa [F, smul_smul, mul_comm, add_comm] using! h
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f' := fun _ => 0)
    (C := 0) hF hD (by simp) 1 (by simp)
  have eq : F 1 = F 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))
  simp only [F, mul_one, mul_zero, Real.exp_zero, one_smul, hzero] at eq
  have heq := congrArg (fun z : E => Real.exp a • z) eq
  simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at heq
  have hb := (T 1).le_opNorm e
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  have hle := le_of_mul_le_mul_right hb (norm_pos_iff.mpr he)
  have hex := Real.add_one_le_exp a
  unfold a at *
  linarith
