import OMAStatements.S_mo_395855

/-!
# Biconjugate of a quasiconvex lower semi-continuous function

Proof of `OMA.S_mo_395855.main`:
For any finite-dimensional real inner product space `E` and any quasiconvex lower
semicontinuous `f : E → ENNReal` with bounded effective domain `C = {x | f x ≠ ⊤}` and
`f 0 = ⊤`, we prove by induction on `Module.finrank ℝ E` that for every `M : ℝ`,
there exists `w : E →L[ℝ] ℝ` such that `((w x + M : ℝ) : EReal) ≤ (f x : EReal)` for all
`x : E`. Taking the pointwise supremum over all such continuous affine minorants (`f**`)
yields a convex lower semicontinuous `g : E → EReal` with `g ≤ f` and `g 0 = ⊤`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/672e9cc929fd6c97514a47d656da5d65783c64cb/proofs/mo-395855.lean
-- Source: Namch96, https://mathoverflow.net/questions/395855
namespace OMA.P_mo_395855

private lemma exists_dual_functional
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ENNReal} (hq : OMA.S_mo_395855.Quasiconvex f) (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x : E | f x ≠ ⊤}) (hf0 : f 0 = ⊤) (M : ℝ) :
    ∃ w : E →L[ℝ] ℝ, ∀ x : E, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) := by
  let C : Set E := {x : E | f x ≠ ⊤}
  have hCconv : Convex ℝ C := fun x hx y hy a b ha hb hab =>
    ((hq _ (le_max_left (f x) (f y)) (le_max_right (f x) (f y)) ha hb hab).trans_lt
      (max_lt hx.lt_top hy.lt_top)).ne
  -- Only points of the effective domain matter.
  suffices ∃ w : E →L[ℝ] ℝ, ∀ x ∈ C, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) by
    obtain ⟨w, hw⟩ := this
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x ∈ C
    · exact hw x hx
    · simp [not_not.1 hx]
  -- Induction: restrict to a proper subspace, then extend by Hahn-Banach.
  have extendFrom (S : Submodule ℝ E) (hS : S ≠ ⊤) (T : ℝ) :
      ∃ w : E →L[ℝ] ℝ, ∀ x ∈ S, ((w x + T : ℝ) : EReal) ≤ (f x : EReal) := by
    have := Submodule.finrank_lt hS
    obtain ⟨w, hw⟩ := exists_dual_functional (f := fun y : S => f y)
      (fun r => (hq r).linear_preimage S.subtype) (hlsc.comp continuous_subtype_val)
      (isometry_subtype_coe.antilipschitz.isBounded_preimage hbdd) hf0 T
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq S w
    exact ⟨g, fun x hx => hg ⟨x, hx⟩ ▸ hw ⟨x, hx⟩⟩
  by_cases h0cl : (0 : E) ∈ closure C
  · by_cases hspan : Submodule.span ℝ C = ⊤
    · -- A supporting hyperplane of `C` at `0`.
      have hz : (0 : E) ∈ affineSpan ℝ C := closure_minimal (subset_affineSpan ℝ C)
        (AffineSubspace.closed_of_finiteDimensional _) h0cl
      obtain ⟨v, hv0, hv⟩ := geometric_hahn_banach_of_nonempty_interior_point hCconv
        (fun h => interior_subset h hf0) (by
          rw [hCconv.interior_nonempty_iff_affineSpan_eq_top, ← AffineSubspace.coe_eq_univ_iff,
            ← affineSpan_insert_eq_affineSpan ℝ hz, affineSpan_insert_zero, hspan]
          rfl)
      simp only [map_zero] at hv
      obtain ⟨w, hw⟩ := extendFrom (LinearMap.ker (v : E →ₗ[ℝ] ℝ))
        (fun h => hv0 (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h))) (M + 1)
      -- The set where `w + M` is not yet a strict minorant is compact.
      let B := {x : E | (f x : EReal) ≤ ((w x + M : ℝ) : EReal)}
      have hBC : B ⊆ C := fun x hx h => by simp [B, h, -EReal.coe_add] at hx
      have hB : IsCompact B := Metric.isCompact_of_isClosed_isBounded
        ((continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlsc fun _ _ h =>
          EReal.coe_ennreal_le_coe_ennreal_iff.2 h).isClosed_epigraph.preimage
            (continuous_id.prodMk (continuous_coe_real_ereal.comp (by fun_prop))))
        (hbdd.subset hBC)
      have hneg : ∀ x ∈ B, v x < 0 := fun x hx => by
        refine (hv x (hBC hx)).lt_of_ne fun h => ?_
        have := EReal.coe_le_coe_iff.1 ((hw x h).trans hx)
        linarith
      obtain ⟨L, hL⟩ := hB.bddAbove_image (f := fun x => (w x + M) / -v x)
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (neg_pos.2 (hneg x hx)).ne')
      refine ⟨w + max L 0 • v, fun x hx => ?_⟩
      by_cases hxB : x ∈ B
      · have := (div_le_iff₀ (neg_pos.2 (hneg x hxB))).1
          ((hL ⟨x, hxB, rfl⟩).trans (le_max_left L 0))
        refine (EReal.coe_nonpos.2 ?_).trans (EReal.coe_ennreal_nonneg _)
        simp
        linarith
      · refine (EReal.coe_le_coe_iff.2 ?_).trans (not_le.1 hxB).le
        have := mul_nonpos_of_nonneg_of_nonpos (le_max_right L 0) (hv x hx)
        simp
        linarith
    · obtain ⟨w, hw⟩ := extendFrom _ hspan M
      exact ⟨w, fun x hx => hw x (Submodule.subset_span hx)⟩
  · obtain ⟨v, u, hu, hv⟩ :=
      geometric_hahn_banach_point_closed hCconv.closure isClosed_closure h0cl
    rw [map_zero] at hu
    refine ⟨-(max M 0 / u) • v, fun x hx =>
      (EReal.coe_nonpos.2 ?_).trans (EReal.coe_ennreal_nonneg _)⟩
    have := mul_le_mul_of_nonneg_left (hv x (subset_closure hx)).le
      (show 0 ≤ max M 0 / u by positivity)
    rw [div_mul_cancel₀ _ hu.ne'] at this
    simp
    linarith [le_max_left M 0]
termination_by Module.finrank ℝ E

end OMA.P_mo_395855

theorem OMA.solution : type_of% @OMA.S_mo_395855.main := by
  intro d f hq hlsc _ hbdd hf0
  let E := EuclideanSpace ℝ (Fin d)
  let Minorant := {p : (E →L[ℝ] ℝ) × ℝ // ∀ z : E, ((p.1 z + p.2 : ℝ) : EReal) ≤ (f z : EReal)}
  let g : E → EReal := fun x => ⨆ p : Minorant, ((p.1.1 x + p.1.2 : ℝ) : EReal)
  refine ⟨g, ⟨fun x => ?_, fun x y a b ha hb hab => iSup_le fun p => ?_⟩,
    lowerSemicontinuous_iSup fun p => ?_, fun x => iSup_le fun p => p.2 x,
    (EReal.eq_top_iff_forall_lt _).2 fun M => ?_⟩
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_iSup_of_le (⟨0, fun z => by simpa using EReal.coe_ennreal_nonneg _⟩ : Minorant) le_rfl)
  · have h : p.1.1 (a • x + b • y) + p.1.2 =
        a * (p.1.1 x + p.1.2) + b * (p.1.1 y + p.1.2) := by
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination -p.1.2 * hab
    rw [h, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_iSup_of_le p le_rfl) (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left (le_iSup_of_le p le_rfl) (EReal.coe_nonneg.2 hb))
  · exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  · obtain ⟨w, hw⟩ := OMA.P_mo_395855.exists_dual_functional hq hlsc hbdd hf0 (M + 1)
    refine lt_of_lt_of_le ?_ (le_iSup_of_le (⟨(w, M + 1), hw⟩ : Minorant) le_rfl)
    exact EReal.coe_lt_coe_iff.2 (by simp)
