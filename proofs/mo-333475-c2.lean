import OMAStatements.S_mo_333475_c2

open OMA.S_mo_333475_c2

theorem OMA.solution : type_of% @OMA.S_mo_333475_c2.main := by
  intro m k n b U hU f hf V hrat hmem hleast p₀ hmax
  let D := {p : U | Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀)}
  let E := {p : U | V p = V p₀}
  let I := {s // Module.finrank ℝ (plane b s) < Module.finrank ℝ (V p₀)}
  have hd : D = ⋂ s : I, (incidence U f (plane b s.val))ᶜ := by
    ext p
    rw [Set.mem_iInter]
    constructor
    · intro hp s hs
      change Module.finrank ℝ (V p) = Module.finrank ℝ (V p₀) at hp
      exact s.property.not_ge (hp.ge.trans (Submodule.finrank_mono (hleast p s.val hs)))
    · intro hp
      apply le_antisymm (hmax p)
      by_contra! h
      obtain ⟨s, hs⟩ := hrat p
      exact hp ⟨s, hs ▸ h⟩ (hs ▸ hmem p)
  have he : E = D ∩ incidence U f (V p₀) := by
    ext p
    constructor
    · intro (hp : V p = V p₀)
      exact ⟨congrArg (fun W : Submodule ℝ (Space m) => Module.finrank ℝ W) hp,
        hp ▸ hmem p⟩
    · rintro ⟨hdp, hp⟩
      apply Submodule.eq_of_le_of_finrank_eq _ hdp
      obtain ⟨s, hs⟩ := hrat p₀
      rw [hs] at hp ⊢
      exact hleast p s hp
  have hc (W : Submodule ℝ (Space m)) : IsClosed (incidence U f W) := by
    unfold incidence
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => W.closed_of_finiteDimensional.preimage
      ((hf i).continuousOn.domRestrict)
  have hg : IsGδ D := by
    rw [hd]
    exact IsGδ.iInter_of_isOpen fun s => (hc (plane b s.val)).isOpen_compl
  have eg : IsGδ E := by
    rw [he]
    exact hg.inter (hc (V p₀)).isGδ
  exact ⟨hd, he, hg, eg⟩
