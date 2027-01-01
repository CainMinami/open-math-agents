import OMAStatements.S_mo_402181_c2
open OMA.S_mo_402181_c2
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_402181_c2.main := by
  intro n m hm X x y H b c sym w t v hw flow r g K V
  have chain (i : Fin m) (u : ℝ → Weight n) (a : ℝ) (d : Weight n)
      (hu : HasDerivAt u d a) :
      HasDerivAt (fun s => model H b c (x i) (u s) - y i)
        ⟪H (x i) (u a) + b (x i), d⟫ a := by
    have h := (H (x i)).hasFDerivAt.comp_hasDerivAt a hu
    have q := (((h.inner ℝ hu).div_const 2).add
      ((hasDerivAt_const a (b (x i))).inner ℝ hu)).add_const (c (x i))
    convert q.sub_const (y i) using 1
    all_goals first | rfl | (simp only [Function.comp_apply, inner_add_right, inner_zero_left, sym (x i) d, real_inner_comm d]; ring)

  have hv : v = V := by
    apply ext_inner_right ℝ
    intro d
    have line : HasDerivAt (fun a : ℝ => w t + a • d) d 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (w t))
    have sq (i : Fin m) : HasDerivAt
        (fun a : ℝ => (model H b c (x i) (w t + a • d) - y i)^2)
        (2 * (r t i * ⟪g t i, d⟫)) 0 := by
      simpa [r, g, mul_assoc] using! (chain i _ _ _ line).fun_pow 2
    have e := (flow d).unique ((HasDerivAt.fun_sum
      (u := Finset.univ) (fun i _ => sq i)).div_const (m : ℝ))
    rw [inner_neg_left, ← Finset.mul_sum] at e
    simp only [V, velocity, real_inner_smul_left, sum_inner]
    rw [← neg_inj, e]
    ring
  have hg (i : Fin m) : HasDerivAt (fun s => g s i) (H (x i) V) t := by
    rw [← hv]
    exact ((H (x i)).hasFDerivAt.comp_hasDerivAt t hw).add_const (b (x i))
  refine ⟨hv, ?_, hg, ?_⟩
  · intro i
    have h : HasDerivAt (fun s => r s i) ⟪g t i, v⟫ t := chain i w t v hw
    rw [hv] at h
    simp only [V, velocity, real_inner_smul_right, inner_sum] at h
    simpa only [K, mul_comm] using h
  · intro i j
    rw [add_comm]
    exact (hg i).inner ℝ (hg j)
