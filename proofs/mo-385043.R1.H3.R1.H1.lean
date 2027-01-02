import OMAReductions.R_mo_385043_R1_H3_R1

-- Credit: @Qwert-ly

/-!
# Conical combinations on a supporting face

The supporting functional is nonnegative on each generator and vanishes
on the given combination. Thus it vanishes on every generator with a
nonzero coefficient, so the same combination uses only generators on the face.
-/

open OMA.S_mo_385043

theorem OMA.solution : OMA.R_mo_385043_R1_H3_R1.H1 := by
  intro d τ σ hface s hs x hx hxHull
  obtain ⟨m, hnonneg, hτ⟩ := hface
  let L := dotProductEquiv ℝ (Fin d) m
  have hxZero : L x = 0 := ((hτ x).mp hx).2
  obtain ⟨c, hsupport, hc, hsum⟩ := PointedCone.mem_hull_set.mp hxHull
  change ∑ v ∈ c.support, c v • v = x at hsum

  have hterms : ∀ v ∈ c.support, 0 ≤ c v * L v := by
    intro v hv
    exact mul_nonneg (hc v) (hnonneg v (hs (hsupport hv)))
  have htotal : ∑ v ∈ c.support, c v * L v = 0 := by
    calc
      ∑ v ∈ c.support, c v * L v = L (∑ v ∈ c.support, c v • v) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = L x := congrArg L hsum
      _ = 0 := hxZero

  have hzero : ∀ v ∈ c.support, c v * L v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterms).mp htotal
  refine PointedCone.mem_hull_set.mpr ⟨c, ?_, hc, hsum⟩
  intro v hv
  have hvs : v ∈ s := hsupport hv
  have hcv : c v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have hvZero : L v = 0 := (mul_eq_zero.mp (hzero v hv)).resolve_left hcv
  exact ⟨hvs, (hτ v).mpr ⟨hs hvs, hvZero⟩⟩
