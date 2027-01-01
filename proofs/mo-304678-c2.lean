import OMAStatements.S_mo_304678_c2

open scoped RealInnerProductSpace
open OMA.S_mo_304678_c2

theorem OMA.solution : type_of% @OMA.S_mo_304678_c2.main := by
  classical
  intro E _ _ P height d x hpos hroot hd hx good a ha
  let U := nilRoots P d
  let y := x + rho U
  -- Minimize height among roots with the same fair pairing as a.
  let F := U.filter fun z => ⟪y, z⟫ = ⟪y, a⟫
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨ha, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image F height ⟨a, haF⟩
  obtain ⟨hmU, heq⟩ := Finset.mem_filter.mp hm
  have anti : ∀ b ∈ P, ¬ 0 < d b → ⟪b, m⟫ ≤ 0 := by
    intro b hb hle
    have db := le_antisymm (le_of_not_gt hle) (hd b hb)
    have bn : b ≠ 0 := by
      intro h
      simpa [h] using hpos b hb
    have bb : 0 < ⟪b, b⟫ := real_inner_self_pos.mpr bn
    have perm : ∀ z ∈ U, rootReflection b z ∈ U := by
      intro z hz
      obtain ⟨hzP, hzpos⟩ := Finset.mem_filter.mp hz
      have hdz : 0 < d (rootReflection b z) := by
        simpa [rootReflection, db] using hzpos
      refine Finset.mem_filter.mpr ⟨?_, hdz⟩
      rcases hroot b hb z hzP with h | h
      · exact h
      · have hn := hd _ h
        rw [map_neg] at hn
        linarith
    have flip (z : E) : ⟪rootReflection b z, b⟫ = -⟪z, b⟫ := by
      rw [rootReflection, inner_sub_left, real_inner_smul_left,
        div_mul_cancel₀ _ bb.ne']
      ring
    have inv (z : E) : rootReflection b (rootReflection b z) = z := by
      rw [rootReflection, flip, rootReflection, mul_neg, neg_div, neg_smul,
        sub_neg_eq_add, sub_add_cancel]
    -- The reflection permutes U and reverses the b-component of its sum.
    have hs : (∑ z ∈ U, -⟪z, b⟫) = ∑ z ∈ U, ⟪z, b⟫ :=
      Finset.sum_bij' (fun z _ => rootReflection b z) (fun z _ => rootReflection b z)
        perm perm (fun z _ => inv z) (fun z _ => inv z) (fun z _ => (flip z).symm)
    rw [Finset.sum_neg_distrib] at hs
    have hy : ⟪y, b⟫ = 0 := by
      dsimp only [y, rho]
      rw [inner_add_left, hx b hb db, real_inner_smul_left, sum_inner]
      linarith
    have hf : rootReflection b m ∈ F := by
      refine Finset.mem_filter.mpr ⟨perm m hmU, ?_⟩
      rw [rootReflection, inner_sub_right, real_inner_smul_right, hy, mul_zero,
        sub_zero, heq]
    have h := hmin _ hf
    rw [rootReflection, map_sub, map_smul, smul_eq_mul] at h
    rw [real_inner_comm]
    by_contra! hp
    exact (not_lt_of_ge h) (sub_lt_self _ (mul_pos
      (div_pos (mul_pos (by norm_num) hp) bb) (hpos b hb)))
  -- At m the positive Levi roots contribute a nonpositive shift.
  have hL : (∑ b ∈ P with ¬ 0 < d b, ⟪b, m⟫) ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    exact anti b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have split := Finset.sum_filter_add_sum_filter_not P (fun b => 0 < d b)
    (fun b => ⟪b, m⟫)
  have hg := good m hmU
  change 0 ≤ ⟪y, a⟫
  rw [← heq]
  dsimp only [y, U, nilRoots, rho] at hg ⊢
  rw [inner_add_left, real_inner_smul_left, sum_inner] at hg ⊢
  linarith
