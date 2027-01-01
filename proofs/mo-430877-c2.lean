import OMAStatements.S_mo_430877_c2
open OMA.S_mo_430877_c2 MeasureTheory Metric Set
open scoped ENNReal

namespace VolumeProof

private lemma separation {X : Type} [TopologicalSpace X] {S : Set X}
    (hc : IsCompact S) {g : X → ℝ} (hg : Continuous g)
    (hp : ∀ x ∈ S, 0 < g x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε ≤ g x := by
  by_cases h : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn h hg.continuousOn
    exact ⟨g z, hp z hz, fun _ hx => hmin hx⟩
  · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩

variable {n : ℕ} {f : E n → ℝ} {M K : Set (E n)}

private lemma hit (hc : IsCompact K) (hf : Continuous f)
    (hm : ∀ x, x ∈ M ↔ f x ≤ 0)
    (h : ∀ ε : ℝ, 0 < ε → (small f K ε).Nonempty) :
    (K ∩ M).Nonempty := by
  by_contra he
  obtain ⟨ε, heps, hb⟩ := separation hc hf (fun x hx =>
    lt_of_not_ge fun hx' => he ⟨x, hx, (hm x).2 hx'⟩)
  obtain ⟨x, hx, hx'⟩ := h ε heps
  exact hx'.not_ge (hb x hx)

-- On the compact set of pairs separated by at least a, the larger
-- residual has positive minimum whenever a exceeds the zero-set diameter.
private lemma width_le (hc : IsCompact K) (hf : Continuous f)
    (hm : ∀ x, x ∈ M ↔ f x ≤ 0) :
    width f K ≤ ediam (K ∩ M) := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  let S := (K ×ˢ K) ∩ {p : E n × E n | a ≤ edist p.1 p.2}
  have hs : IsCompact S := (hc.prod hc).inter_right
    (isClosed_le continuous_const continuous_edist)
  let g := fun p : E n × E n => max (f p.1) (f p.2)
  have hg : Continuous g := (hf.comp continuous_fst).max (hf.comp continuous_snd)
  have hp : ∀ p ∈ S, 0 < g p := by
    intro p hp
    apply lt_of_not_ge
    intro hle
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hle
    exact ha.not_ge (hp.2.trans (ediam_le_iff.mp (le_refl (ediam (K ∩ M)))
      p.1 ⟨hp.1.1, (hm _).2 h₁⟩ p.2 ⟨hp.1.2, (hm _).2 h₂⟩))
  obtain ⟨ε, he, hb⟩ := separation hs hg hp
  apply ha'.not_ge
  refine iInf₂_le_of_le ε he (ediam_le_iff.mpr ?_)
  intro x hx y hy
  exact le_of_not_gt fun hxy =>
    (max_lt hx.2 hy.2).not_ge (hb (x,y) ⟨⟨hx.1, hy.1⟩, hxy.le⟩)

private lemma formula (d : ℕ) (hf : Continuous f) (hm : ∀ x, x ∈ M ↔ f x ≤ 0) :
    μH[(d : ℝ)] M = coverFormula d f := by
  rw [Measure.hausdorffMeasure_apply]
  simp only [ENNReal.rpow_natCast, coverFormula]
  apply le_antisymm
  · refine iSup₂_le fun r hr => le_iSup₂_of_le r hr ?_
    refine le_iInf fun K => le_iInf fun _ => le_iInf fun hU => le_iInf fun hw => ?_
    have hsub (j : ℕ) (ε : ℝ) (he : 0 < ε) : K j ∩ M ⊆ small f (K j) ε :=
      fun x hx => ⟨hx.1, lt_of_le_of_lt ((hm x).1 hx.2) he⟩
    have hd (j : ℕ) : ediam (K j ∩ M) ≤ width f (K j) :=
      le_iInf₂ fun ε he => ediam_mono (hsub j ε he)
    refine iInf₂_le_of_le (fun j => K j ∩ M) ?_ (iInf_le_of_le
      (fun j => (hd j).trans (hw j)) ?_)
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, K j by rw [hU]; trivial)
      exact mem_iUnion.mpr ⟨j, hj, hx⟩
    · refine ENNReal.tsum_le_tsum fun j => iSup_le fun hj => ?_
      exact le_iSup_of_le (fun ε he => hj.mono (hsub j ε he)) (pow_le_pow_left' (hd j) d)
  -- Extend a fine cover to the whole space by adjoining compact regions
  -- bounded away from zero. These contribute nothing to limiting widths.
  · refine iSup₂_le fun r hr => le_iSup₂_of_le (min r 1) (lt_min hr one_pos) ?_
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hdiam => ?_
    let A := fun j : ℕ => closedBall (0 : E n) j ∩ {x | 1 / (j + 1 : ℝ) ≤ f x}
    let K := fun j : ℕ => closure (t j) ∪ A j
    have hc (j : ℕ) : IsCompact (K j) := by
      have hb : Bornology.IsBounded (t j) := isBounded_iff_ediam_ne_top.mpr
        (lt_of_le_of_lt ((hdiam j).trans (min_le_right _ _)) ENNReal.one_lt_top).ne
      exact hb.isCompact_closure.union ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const hf))
    have hU : ⋃ j, K j = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ M
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hx)
        exact mem_iUnion.mpr ⟨j, Or.inl (subset_closure hj)⟩
      have hp := lt_of_not_ge (mt (hm x).2 hx)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hp
      obtain ⟨l, hl⟩ := exists_nat_gt (dist x 0)
      let j := max k l
      have hk' : (k : ℝ) ≤ j := Nat.cast_le.mpr (le_max_left _ _)
      have hl' : (l : ℝ) ≤ j := Nat.cast_le.mpr (le_max_right _ _)
      exact mem_iUnion.mpr ⟨j, Or.inr ⟨mem_closedBall.mpr (hl.le.trans hl'),
        (one_div_le_one_div_of_le (by positivity) (add_le_add_left hk' 1)).trans hk.le⟩⟩
    have hs (j : ℕ) : K j ∩ M ⊆ closure (t j) := by
      rintro x ⟨hx, hxM⟩
      rcases hx with hx | hx
      · exact hx
      · exact False.elim ((show 0 < 1 / (j + 1 : ℝ) by positivity).not_ge
          (hx.2.trans ((hm x).1 hxM)))
    have hw (j : ℕ) : width f (K j) ≤ ediam (t j) :=
      (width_le (hc j) hf hm).trans ((ediam_mono (hs j)).trans_eq (ediam_closure _))
    refine iInf₂_le_of_le K hc (iInf₂_le_of_le hU
      (fun j => (hw j).trans ((hdiam j).trans (min_le_left _ _))) ?_)
    refine ENNReal.tsum_le_tsum fun j => iSup_le fun hj => ?_
    have hn : (t j).Nonempty := by
      by_contra he
      have hne := (hit (hc j) hf hm hj).mono (hs j)
      rw [not_nonempty_iff_eq_empty.mp he, closure_empty] at hne
      exact not_nonempty_empty hne
    exact le_iSup_of_le hn (pow_le_pow_left' (hw j) d)

end VolumeProof

theorem OMA.solution : type_of% @OMA.S_mo_430877_c2.main := by
  intro n m _ P M _ _ _ hM
  apply congrArg (unitFactor (n - m) * ·)
  apply VolumeProof.formula (f := residual P)
  · exact (continuous_pi fun i => (P i).continuous_eval.comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).norm
  · intro x
    rw [hM, OMA.S_mo_430877_c2.residual, norm_le_zero_iff]
    exact (funext_iff).symm
