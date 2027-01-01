import OMAStatements.S_mo_158496_c2

open Filter Manifold
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_158496_c2.main := by
  intro E _ _ _ M _ _ _ _ _ _
  rintro ⟨V, φ, _, hn, hcurve, hconv⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨p, k, hk, hp⟩ := CompactSpace.tendsto_subseq (fun n : ℕ ↦ φ n x)
  have ht : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  have fixed : (fun s ↦ φ s p) = fun _ ↦ p := by
    funext s
    have hlim : Tendsto (fun n ↦ dist (φ s (φ (k n) x)) (φ (k n) x))
        atTop (𝓝 (dist (φ s p) p)) :=
      (((φ.continuous_toFun s).tendsto p).comp hp).dist hp
    have hz : Tendsto (fun n ↦ dist (φ s (φ (k n) x)) (φ (k n) x))
        atTop (𝓝 0) := by
      simp only [← φ.map_add, add_comm s]
      simpa only [Function.comp_def, φ.map_add] using (hconv (φ s x) x).comp ht
    exact dist_eq_zero.mp (tendsto_nhds_unique hlim hz)
  have h := hcurve p
  rw [fixed] at h
  have hd := (h 0).mfderiv
  rw [mfderiv_const] at hd
  apply hn p
  change (0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) p) =
    (1 : ℝ →L[ℝ] ℝ).smulRight (V p) at hd
  simpa [ContinuousLinearMap.smulRight_apply] using (DFunLike.congr_fun hd (1 : ℝ)).symm
