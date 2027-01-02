import OMAStatements.S_mo_145331_c2

open OMA.S_mo_145331_c2 MeasureTheory Manifold Set
open scoped ContDiff Bundle InnerProductSpace

private theorem extendTests {X : Type} [MeasurableSpace X] {μ : Measure X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (j : W →L[ℝ] Lp ℝ 2 μ) {S : Set W} (hd : Dense S)
    (hs : ∀ v ∈ S, ∃ w, ∀ᵐ x ∂μ, 0 ≤ j w x ∧ 0 ≤ j v x + j w x) :
    assertion j := by
  intro u f h
  suffices he : (u, f) ∈ graph j from ⟨⟨(u,f), he, rfl⟩, he⟩
  change ∀ v, eps j u v = ⟪f, j v⟫_ℝ
  have hc : IsClosed {v | eps j u v = ⟪f, j v⟫_ℝ} := by
    unfold eps
    exact isClosed_eq (by fun_prop) (by fun_prop)
  intro v
  apply closure_minimal _ hc (hd v)
  intro a ha
  obtain ⟨w, hw⟩ := hs a ha
  have h₁ := h w (hw.mono fun _ hx => hx.1)
  have h₂ := h (a + w) (by
    rw [map_add]
    filter_upwards [hw, Lp.coeFn_add (j a) (j w)] with x hx he
    rw [he]
    exact hx.2)
  change eps j u a = ⟪f, j a⟫_ℝ
  unfold eps at *
  rw [map_add, inner_add_right, inner_add_right, inner_add_right] at h₂
  linarith only [h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_145331_c2.main := by
  constructor
  · intro E _ _ _ M _ _ _ _ _ _ _ _ _ _ vol _ H _ _ _ j _ _ liftTest hd
    apply extendTests j hd
    rintro v ⟨g, hg, hk, hv⟩
    obtain ⟨K, hK, hi, -⟩ := exists_compact_between
      (show IsCompact (tsupport g) from hk) isOpen_univ (subset_univ _)
    obtain ⟨b, hb, hb1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
      (n := ⊤) 𝓘(ℝ, E) (s := (interior K)ᶜ) isOpen_interior.isClosed_compl
      (isClosed_tsupport g) (disjoint_right.mpr fun _ hx hn => hn (hi hx))
    have hbK : HasCompactSupport (⇑b) :=
      HasCompactSupport.intro' hK hK.isClosed fun x hx => hb
        (show x ∈ (interior K)ᶜ from fun h => hx (interior_subset h))
    obtain ⟨w, hw, -⟩ := liftTest (g * g + ⇑b * ⇑b)
      ((hg.mul hg).add (b.contMDiff.mul b.contMDiff))
      (hk.mul_right.add hbK.mul_right)
    refine ⟨w, ?_⟩
    filter_upwards [hv, hw] with x hx hy
    rw [hx, hy]
    simp only [Pi.add_apply, Pi.mul_apply]
    constructor
    · nlinarith [sq_nonneg (g x), sq_nonneg (b x)]
    · by_cases h : g x = 0
      · rw [h]; nlinarith [sq_nonneg (b x)]
      · have he : b x = 1 := hb1 (subset_tsupport g h)
        rw [he]
        nlinarith [sq_nonneg (g x + 1/2)]
  · intro Y _ ν H _ _ _ j _ _ _ hC
    apply extendTests j dense_univ
    intro v _
    obtain ⟨w, hw, -⟩ := hC v (fun t => |t|) (abs_zero) (by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b)
    refine ⟨w, ?_⟩
    filter_upwards [hw] with x hx
    rw [hx]
    exact ⟨abs_nonneg _, by linarith [neg_le_abs (j v x)]⟩
