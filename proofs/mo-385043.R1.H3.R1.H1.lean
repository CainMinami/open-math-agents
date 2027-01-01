import OMAReductions.R_mo_385043_R1_H3_R1

-- Step mo-385043.R1.H3.R1.H1
-- Reduction by @Qwert-ly. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- A supporting functional m is nonnegative on the cone and vanishes at x. Induction over the
-- conic hull shows every element y of hull s has m y >= 0, and m y = 0 forces y into
-- hull (s ∩ τ): the pieces of a sum or nonzero multiple with m-value zero all lie on the face.

open OMA.S_mo_385043

theorem OMA.solution : OMA.R_mo_385043_R1_H3_R1.H1 := by
  intro d τ σ hface s hs x hxτ hx
  obtain ⟨m, hpos, hτ⟩ := hface
  have key : ∀ y ∈ PointedCone.hull ℝ s, 0 ≤ dotR m y ∧
      (dotR m y = 0 → y ∈ PointedCone.hull ℝ (s ∩ (τ : Set (Fin d → ℝ)))) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      refine ⟨hpos y (hs hy'), fun h0 => ?_⟩
      exact Submodule.subset_span ⟨hy', (hτ y).2 ⟨hs hy', h0⟩⟩
    | zero => exact ⟨by simp [dotR], fun _ => zero_mem _⟩
    | add y z _ _ hy hz =>
      have e : dotR m (y + z) = dotR m y + dotR m z := by
        simp only [dotR, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [e]
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1, hz2⟩ := hz
      refine ⟨add_nonneg hy1 hz1, fun h0 => add_mem (hy2 (by linarith)) (hz2 (by linarith))⟩
    | smul c y _ hy =>
      have e : dotR m (c • y) = (c : ℝ) * dotR m y := by
        simp only [dotR, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change m i * ((c : ℝ) * y i) = (c : ℝ) * (m i * y i)
        ring
      rw [e]
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨mul_nonneg c.2 hy1, fun h0 => ?_⟩
      rcases mul_eq_zero.mp h0 with hc | hc
      · have : c = 0 := Subtype.ext hc
        rw [this, zero_smul]
        exact zero_mem _
      · exact Submodule.smul_mem _ c (hy2 hc)
  exact (key x hx).2 ((hτ x).1 hxτ).2
