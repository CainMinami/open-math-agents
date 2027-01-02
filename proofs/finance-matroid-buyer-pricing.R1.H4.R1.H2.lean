import OMAReductions.R_finance_matroid_buyer_pricing_R1_H4_R1

-- Credit: @charlesbreeze with Gemini Neon (student proof), reviewed by GPT-6.
-- Credit: @iKzN (#424385), @nlhoahiep (statement), @zebramaster (exchange graph).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424385
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01e4e7bd31b382b0bdab43be86dbd41598857035/reductions/finance-matroid-buyer-pricing.R1.H4.R1.lean
-- Source: https://arxiv.org/abs/2007.08759
-- Proof draft: Gemini Neon, https://gemini.google.com/app/cee80d3974a225d9 ; reviewed locally.

theorem OMA.solution : OMA.R_finance_matroid_buyer_pricing_R1_H4_R1.H2 := by
  classical
  intro α _ A B hA hB C D supp hex W
  let f : Set α × Set α → Set α × Set α := fun p =>
    if hp : p ∈ D then
      ((hex p hp).choose, (hex p hp).choose_spec.2.choose)
    else
      p
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
  · intro p hp
    rcases hp with ⟨hpD, hpsupp⟩
    have hfp : f p = ((hex p hpD).choose, (hex p hpD).choose_spec.2.choose) := dif_pos hpD
    set U := (hex p hpD).choose
    set V := (hex p hpD).choose_spec.2.choose
    have hU : U ∈ A := (hex p hpD).choose_spec.1
    have hV : V ∈ B := (hex p hpD).choose_spec.2.choose_spec.1
    have hUV : U \ V = p.1 \ p.2 := (hex p hpD).choose_spec.2.choose_spec.2.1
    have hVU : V \ U = p.2 \ p.1 := (hex p hpD).choose_spec.2.choose_spec.2.2.1
    have hUne : U ≠ p.1 := (hex p hpD).choose_spec.2.choose_spec.2.2.2
    rw [hfp]
    refine ⟨⟨hU, ?_⟩, ⟨hV, ?_⟩, ?_⟩
    · intro hUB
      have hUC : U ∈ C := ⟨hU, hUB⟩
      have hsub : U ∩ p.2 ⊆ p.1 ∩ p.2 := by
        intro x ⟨hxU, hxp2⟩
        refine ⟨?_, hxp2⟩
        by_contra hxp1
        have hx : x ∈ p.2 \ p.1 := ⟨hxp2, hxp1⟩
        rw [← hVU] at hx
        exact hx.2 hxU
      have heq : U ∩ p.2 = p.1 ∩ p.2 := by
        by_contra hne
        exact (hpD.2.2 U hUC).1 (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hp1sub : p.1 ⊆ U := by
        intro x hxp1
        by_cases hxp2 : x ∈ p.2
        · have hx : x ∈ p.1 ∩ p.2 := ⟨hxp1, hxp2⟩
          rw [← heq] at hx
          exact hx.1
        · have hx : x ∈ p.1 \ p.2 := ⟨hxp1, hxp2⟩
          rw [← hUV] at hx
          exact hx.1
      exact hUne (hA p.1 hpD.1.1 U hU hp1sub).symm
    · intro hVA
      have hVC : V ∈ C := ⟨hVA, hV⟩
      have hVne : V ≠ p.2 := by
        intro hVeq
        have hUsub : U ⊆ p.1 := by
          intro x hxU
          by_cases hxp2 : x ∈ p.2
          · by_contra hxp1
            have hx : x ∈ p.2 \ p.1 := ⟨hxp2, hxp1⟩
            rw [← hVU, hVeq] at hx
            exact hx.2 hxU
          · have hx : x ∈ U \ V := ⟨hxU, by rwa [hVeq]⟩
            rw [hUV] at hx
            exact hx.1
        exact hUne (hA U hU p.1 hpD.1.1 hUsub)
      have hsub : p.1 ∩ V ⊆ p.1 ∩ p.2 := by
        intro x ⟨hxp1, hxV⟩
        refine ⟨hxp1, ?_⟩
        by_contra hxp2
        have hx : x ∈ p.1 \ p.2 := ⟨hxp1, hxp2⟩
        rw [← hUV] at hx
        exact hx.2 hxV
      have heq : p.1 ∩ V = p.1 ∩ p.2 := by
        by_contra hne
        exact (hpD.2.2 V hVC).2 (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have hp2sub : p.2 ⊆ V := by
        intro x hxp2
        by_cases hxp1 : x ∈ p.1
        · have hx : x ∈ p.1 ∩ p.2 := ⟨hxp1, hxp2⟩
          rw [← heq] at hx
          exact hx.2
        · have hx : x ∈ p.2 \ p.1 := ⟨hxp2, hxp1⟩
          rw [← hVU] at hx
          exact hx.1
      exact hVne (hB p.2 hpD.2.1.2 V hV hp2sub).symm
    · dsimp only [supp] at hpsupp ⊢
      rw [hUV, hVU]
      exact hpsupp
  · intro p₁ hp₁ p₂ hp₂ hfeq
    rcases hp₁ with ⟨hp₁D, _⟩
    rcases hp₂ with ⟨hp₂D, _⟩
    have hfp₁ : f p₁ = ((hex p₁ hp₁D).choose, (hex p₁ hp₁D).choose_spec.2.choose) := dif_pos hp₁D
    have hfp₂ : f p₂ = ((hex p₂ hp₂D).choose, (hex p₂ hp₂D).choose_spec.2.choose) := dif_pos hp₂D
    rw [hfp₁, hfp₂] at hfeq
    have hUeq : (hex p₁ hp₁D).choose = (hex p₂ hp₂D).choose := congrArg Prod.fst hfeq
    have hVeq : (hex p₁ hp₁D).choose_spec.2.choose = (hex p₂ hp₂D).choose_spec.2.choose :=
      congrArg Prod.snd hfeq
    have hdiff1 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := by
      exact ((hex p₁ hp₁D).choose_spec.2.choose_spec.2.1).symm.trans
        ((congrArg₂ (fun (x y : Set α) => x \ y) hUeq hVeq).trans
          (hex p₂ hp₂D).choose_spec.2.choose_spec.2.1)
    have hdiff2 : p₁.2 \ p₁.1 = p₂.2 \ p₂.1 := by
      exact ((hex p₁ hp₁D).choose_spec.2.choose_spec.2.2.1).symm.trans
        ((congrArg₂ (fun (x y : Set α) => x \ y) hVeq hUeq).trans
          (hex p₂ hp₂D).choose_spec.2.choose_spec.2.2.1)
    have hsub1 : p₂.1 ∩ p₁.2 ⊆ p₁.1 ∩ p₁.2 := by
      intro x ⟨hxp₂1, hxp₁2⟩
      refine ⟨?_, hxp₁2⟩
      by_contra hxp₁1
      have hx : x ∈ p₁.2 \ p₁.1 := ⟨hxp₁2, hxp₁1⟩
      rw [hdiff2] at hx
      exact hx.2 hxp₂1
    have heq1 : p₂.1 ∩ p₁.2 = p₁.1 ∩ p₁.2 := by
      by_contra hne
      exact (hp₁D.2.2 p₂.1 hp₂D.1).1 (ssubset_iff_subset_ne.mpr ⟨hsub1, hne⟩)
    have hp1sub : p₁.1 ⊆ p₂.1 := by
      intro x hxp₁1
      by_cases hxp₁2 : x ∈ p₁.2
      · have hx : x ∈ p₁.1 ∩ p₁.2 := ⟨hxp₁1, hxp₁2⟩
        rw [← heq1] at hx
        exact hx.1
      · have hx : x ∈ p₁.1 \ p₁.2 := ⟨hxp₁1, hxp₁2⟩
        rw [hdiff1] at hx
        exact hx.1
    have h1 : p₁.1 = p₂.1 := hA p₁.1 hp₁D.1.1 p₂.1 hp₂D.1.1 hp1sub
    have hp2sub : p₁.2 ⊆ p₂.2 := by
      intro x hxp₁2
      by_cases hxp₁1 : x ∈ p₁.1
      · by_contra hxp₂2
        have hx : x ∈ p₂.1 \ p₂.2 := ⟨by rwa [← h1], hxp₂2⟩
        rw [← hdiff1] at hx
        exact hx.2 hxp₁2
      · have hx : x ∈ p₁.2 \ p₁.1 := ⟨hxp₁2, hxp₁1⟩
        rw [hdiff2] at hx
        exact hx.1
    have h2 : p₁.2 = p₂.2 := hB p₁.2 hp₁D.2.1.2 p₂.2 hp₂D.2.1.2 hp2sub
    exact Prod.ext h1 h2
