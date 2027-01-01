import OMAReductions.R_mo_121967_R1_H1_R1

-- Credit: @charlesbreeze (GPT-6, dense extension proof)
-- Parent: @qixingyiguan
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424369
-- Source: https://mathoverflow.net/questions/121967

theorem OMA.solution : OMA.R_mo_121967_R1_H1_R1.H2 := by
  classical
  intro X _ _ s t hs l u hl hu hu0 hpos h
  let S := Set.range s
  have hd : Dense S := hs
  let f : S → X := fun x => t (Function.invFun s x.val)
  have fe (i : ℕ) : f ⟨s i, ⟨i, rfl⟩⟩ = t i := by
    have hh : s (Function.invFun s (s i)) = s i := Function.invFun_eq ⟨i, rfl⟩
    have := (h (Function.invFun s (s i)) i).2
    rw [hh, dist_self, hu0] at this
    exact dist_eq_zero.mp (le_antisymm this (dist_nonneg))
  have bound (x y : S) : l (dist (x : X) y) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ u (dist (x : X) y) := by
    have hx : s (Function.invFun s x.val) = x.val := Function.invFun_eq x.property
    have hy : s (Function.invFun s y.val) = y.val := Function.invFun_eq y.property
    simpa only [hx, hy] using h (Function.invFun s x.val) (Function.invFun s y.val)
  have hf : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := (Metric.continuousAt_iff.mp (hu.continuousAt (x := 0))) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x y hxy
    have hh : dist (u (dist (x : X) y)) (u 0) < ε :=
      hsmall (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
        Subtype.dist_eq] using hxy)
    rw [hu0, Real.dist_eq, sub_zero, abs_lt] at hh
    exact lt_of_le_of_lt (bound x y).2 hh.2
  let g := hd.extend f
  have gc : Continuous g := (hd.uniformContinuous_extend hf).continuous
  have ge (i : ℕ) : g (s i) = t i := by
    change hd.extend f (↑(⟨s i, ⟨i, rfl⟩⟩ : S)) = _
    rw [hd.extend_eq hf.continuous]
    exact fe i
  have lower (x y : X) : l (dist x y) ≤ dist (g x) (g y) := by
    refine hs.induction_on₂ (p := fun x y => l (dist x y) ≤ dist (g x) (g y))
      (isClosed_le (hl.comp (continuous_fst.dist continuous_snd))
        ((gc.comp continuous_fst).dist (gc.comp continuous_snd))) ?_ x y
    intro i j
    simpa only [ge] using (h i j).1

  refine ⟨⟨g, gc⟩, ?_, ge⟩
  intro x y hxy
  by_contra hne
  have hp := hpos _ (dist_pos.mpr hne)
  have hb := lower x y
  change g x = g y at hxy
  rw [hxy, dist_self] at hb
  exact (not_lt_of_ge hb) hp
