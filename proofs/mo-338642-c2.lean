import OMAStatements.S_mo_338642_c2
import Mathlib.Init

open OMA.S_mo_338642_c2

theorem OMA.solution : type_of% @OMA.S_mo_338642_c2.main := by
  intro V E G hG v
  constructor
  · constructor
    · rintro hp ⟨w, he, hf⟩
      obtain ⟨f, hg, hv, hm⟩ := hp w he
      exact hm (hf f hg hv)
    · intro h w he
      apply Classical.byContradiction
      intro hn
      apply h
      refine ⟨w, he, ?_⟩
      intro f hg hv
      exact Classical.byContradiction (fun hm => hn ⟨f, hg, hv, hm⟩)
  · intro ht
    constructor
    · rintro hp ⟨w, he, hu⟩
      obtain ⟨f, hg, hv, hm⟩ := hp w he
      have he' := ((hG.2.2 f hg).2 v w).mpr he
      rw [hv] at he'
      exact hm (hu (f w) he')
    · intro h w he
      apply Classical.byContradiction
      intro hn
      apply h
      refine ⟨w, he, ?_⟩
      intro x hx
      obtain ⟨f, hg, hv, hw⟩ := ht v w v x he hx
      apply Classical.byContradiction
      intro hne
      exact hn ⟨f, hg, hv, fun e => hne (hw.symm.trans e)⟩
