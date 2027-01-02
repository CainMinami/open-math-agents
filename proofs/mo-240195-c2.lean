import OMAStatements.S_mo_240195_c2

open MeasureTheory UniformSpace TopologicalSpace
open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240195_c2.main) := by
  classical
  rintro ⟨G, grp, top, tg, nc, sep, H, K, nh, ih, ch, nk, ik, ck, ρ, π, _, _,
    T, X, mx, μ, E, ne, ie, ce, σ, F, ht, hc, hn, cut, ⟨d, hd⟩, intertwine, bad⟩
  let L := Completion (H ⊗[ℂ] K)
  have iso (g : G) (z : L) : ‖T g z‖ = ‖z‖ := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (T g).continuous.norm continuous_norm
    · intro u
      rw [ht, Completion.norm_coe, Completion.norm_coe, LinearIsometryEquiv.norm_map]
  -- Compute the localized norm from any representative of the cutoff.
  have localNorm (z w : L) (s : Set X) (hs : MeasurableSet s)
      (hw : ∀ᵐ x ∂μ, F w x = if x ∈ s then F z x else 0) :
      (∫ x in s, ‖F z x‖ ^ 2 ∂μ) = ‖w‖ ^ 2 := by
    rw [← integral_indicator hs, ← (hn w).2]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    by_cases h : x ∈ s <;> simp [Set.indicator, hx, h]
  have pointwiseNorm (g : G) (z : L) :
      ∀ᵐ x ∂μ, ‖σ x g (F z x)‖ = ‖F z x‖ := by
    have eq := Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (hn (T g z)).1 (hn z).1 (by
        intro s hs _
        obtain ⟨w, hw⟩ := cut z s hs
        rw [localNorm z w s hs hw, ← iso g w]
        apply localNorm _ _ s hs
        filter_upwards [hw, intertwine g w, intertwine g z] with x hx hw' hz'
        by_cases h : x ∈ s <;> simp [hw', hz', hx, h])
    filter_upwards [eq, intertwine g z] with x hx hx'
    change ‖F (T g z) x‖ ^ 2 = ‖F z x‖ ^ 2 at hx
    rw [hx'] at hx
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx
  have common : ∀ᵐ x ∂μ, ∀ i j : ℕ,
      ‖σ x (denseSeq G i) (F (d j) x)‖ = ‖F (d j) x‖ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => pointwiseNorm _ _
  apply bad
  filter_upwards [common, hd] with x h hxd
  rintro ⟨g, v, hv⟩
  apply hv
  have aux (i : ℕ) : (fun u : E x => ‖σ x (denseSeq G i) u‖) = fun u => ‖u‖ :=
    hxd.equalizer (σ x (denseSeq G i)).continuous.norm continuous_norm (funext (h i))
  have allG : (fun a : G => ‖σ x a v‖) = fun _ => ‖v‖ :=
    (denseRange_denseSeq G).equalizer (hc x v).norm continuous_const
      (funext fun i => congrFun (aux i) v)
  exact congrFun allG g
