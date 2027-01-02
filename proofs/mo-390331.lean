import OMAStatements.S_mo_390331
import Mathlib

open MeasureTheory OMA.S_mo_390331

-- Every proper affine line is null, by slicing in one coordinate.
private lemma avoid (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ p : ℝ × ℝ, a*p.1 + b*p.2 + c ≠ 0 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
  · by_cases hb : b = 0
    · have ha := h.resolve_right (not_not.mpr hb)
      filter_upwards [volume.ae_ne (-c/a)] with x hx
      exact ae_of_all _ fun y he => hx ((eq_div_iff ha).mpr (by rw [hb] at he; linarith))
    · refine ae_of_all _ fun x => ?_
      filter_upwards [volume.ae_ne ((-c-a*x)/b)] with y hy
      exact fun he => hy ((eq_div_iff hb).mpr (by linarith))
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet

theorem OMA.solution : type_of% @OMA.S_mo_390331.main := by
  rintro X Y ⟨g,h,⟨S,_,hg⟩,⟨T,_,hh⟩,hx⟩ ⟨u,v,⟨U,_,hu⟩,⟨V,_,hv⟩,hy⟩
  let f (q : TropicalAffine) (p : ℝ × ℝ) := q.i*p.1 + q.j*p.2 + q.c
  have good : ∀ᵐ p : ℝ × ℝ, ∀ (q : S) (r : T) (s : U) (t : V),
      let A := p.1 + 2*(f q p - f r p)
      let B := p.2 + 2*(f s p - f t p)
      A ≠ B ∧ A ≠ 0 ∧ B ≠ 0 := by
    simp only [ae_all_iff]
    intro q r s t
    let a : ℝ := 1+2*(q.val.i-r.val.i : ℝ)
    let b : ℝ := 2*(q.val.j-r.val.j : ℝ)
    let c := 2*(q.val.c-r.val.c)
    let d : ℝ := 2*(s.val.i-t.val.i : ℝ)
    let e : ℝ := 1+2*(s.val.j-t.val.j : ℝ)
    let l := 2*(s.val.c-t.val.c)
    have ha : a ≠ 0 := by dsimp [a]; norm_cast; omega
    have he : e ≠ 0 := by dsimp [e]; norm_cast; omega
    have hd : a-d ≠ 0 := by dsimp [a,d]; norm_cast; omega
    filter_upwards [avoid a b c (.inl ha),avoid d e l (.inr he),avoid (a-d) (b-e) (c-l) (.inl hd)]
      with p h₁ h₂ h₃
    dsimp [a,b,c,d,e,l,f] at h₁ h₂ h₃ ⊢
    exact ⟨fun h => h₃ (by linear_combination h),fun h => h₁ (by linear_combination h),
      fun h => h₂ (by linear_combination h)⟩
  apply Measure.interior_eq_empty_of_null (μ := volume)
  rw [← compl_mem_ae_iff]
  filter_upwards [good] with p hp
  obtain ⟨q,hq,h₁⟩ := (hg p).2
  obtain ⟨r,hr,h₂⟩ := (hh p).2
  obtain ⟨s,hs,h₃⟩ := (hu p).2
  obtain ⟨t,ht,h₄⟩ := (hv p).2
  change ¬ (_ ∨ _ ∨ _)
  specialize hp ⟨q,hq⟩ ⟨r,hr⟩ ⟨s,hs⟩ ⟨t,ht⟩
  dsimp [f] at hp
  rintro (⟨h',_⟩|⟨h',_⟩|⟨h',_⟩)
  · apply hp.1; rw [← h₁,← h₂,← h₃,← h₄,← hx,← hy]; exact h'
  · apply hp.2.1; rw [← h₁,← h₂,← hx]; exact h'
  · apply hp.2.2; rw [← h₃,← h₄,← hy]; exact h'
