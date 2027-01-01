import OMAStatements.S_mo_218345_c2

open Set

theorem OMA.solution : type_of% @OMA.S_mo_218345_c2.main := by
  intro h n hn f hf hstrict hr I hI hne x hx
  have branch (t : ℝ) (ht : t ∈ I) : ∃ i, f i (x t) = deriv x t := by
    have hv := (hx t ht).2
    rw [hr] at hv
    exact hv
  -- 若两时刻的分支不同，就在较低分支与其直接后继之间取中线。
  have noSwitch (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (i j : Fin n)
      (hi : f i (x a) = deriv x a) (hj : f j (x b) = deriv x b)
      (hij : i < j) : False := by
    let k : Fin n := ⟨i.val + 1, by omega⟩
    have hik : i < k := Nat.lt_succ_self i.val
    have hkj : k ≤ j := Nat.succ_le_of_lt (show i.val < j.val from hij)
    let m : ℝ → ℝ := fun y => (f i y + f k y) / 2
    have gap (y : ℝ) : f i y < m y ∧ m y < f k y := by
      have hlt := hstrict y hik
      change f i y < f k y at hlt
      unfold m
      constructor <;> linarith
    -- 将轨迹在两时刻之间的限制连续延拓，以便在端点也能使用微积分基本定理。
    have hsub := hI.uIcc_subset ha hb
    let p : ℝ → ℝ := fun t => max (min a b) (min t (max a b))
    have hp (t : ℝ) : p t ∈ uIcc a b :=
      ⟨le_max_left _ _, max_le (min_le_max) (min_le_right _ _)⟩
    have hc : ContinuousOn x I := fun t ht => (hx t ht).1.continuousAt.continuousWithinAt
    have hxp : Continuous (fun t => x (p t)) :=
      hc.comp_continuous (by unfold p; fun_prop) (fun t => hsub (hp t))
    let g := fun t => m (x (p t))
    have hg : Continuous g := ((hf i).comp hxp |>.add ((hf k).comp hxp)).div_const 2
    let G := fun t => ∫ u in (0 : ℝ)..t, g u
    have hG (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt G (m (x t)) t := by
      have he : g t = m (x t) := by
        unfold g p
        rw [min_eq_left ht.2, max_eq_right ht.1]
      rw [← he]
      exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    -- x - G 的导数变号，故由 Darboux 定理必取零值。
    let v := fun t => deriv x t - m (x t)
    have hv : OrdConnected (v '' uIcc a b) :=
      ordConnected_uIcc.image_hasDerivWithinAt (f := fun t => x t - G t)
        (fun t ht => ((hx t (hsub ht)).1.sub (hG t ht)).hasDerivWithinAt)
    have va : v a ≤ 0 := sub_nonpos.mpr (hi ▸ (gap (x a)).1.le)
    have vb : 0 ≤ v b := by
      apply sub_nonneg.mpr
      rw [← hj]
      exact (gap (x b)).2.le.trans ((hstrict (x b)).monotone hkj)
    obtain ⟨t, ht, he⟩ := hv.out (mem_image_of_mem v left_mem_uIcc)
      (mem_image_of_mem v right_mem_uIcc) (show (0 : ℝ) ∈ Icc (v a) (v b) from ⟨va, vb⟩)
    obtain ⟨l, hl⟩ := branch t (hsub ht)
    have eq : f l (x t) = m (x t) := hl.trans (sub_eq_zero.mp he)
    by_cases hli : l ≤ i
    · exact (gap (x t)).1.not_ge (eq ▸ (hstrict (x t)).monotone hli)
    · have hkl : k ≤ l := Nat.succ_le_of_lt (show i.val < l.val from lt_of_not_ge hli)
      exact (gap (x t)).2.not_ge (eq ▸ (hstrict (x t)).monotone hkl)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, hi⟩ := branch a ha
  refine ⟨f i, hf i, fun y => ?_, fun b hb => ?_⟩
  · rw [hr]
    exact ⟨i, rfl⟩
  · obtain ⟨j, hj⟩ := branch b hb
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (noSwitch a b ha hb i j hi hj hij).elim
    · exact hj.symm
    · exact (noSwitch b a hb ha j i hj hi hji).elim
