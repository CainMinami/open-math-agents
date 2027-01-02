import OMAStatements.S_mo_430049_c2
open CategoryTheory OMA.S_mo_430049_c2

private def smallCover : Coverage Bool where
  coverings X := {D | ∃ R : Sieve X, D = R.arrows ∧
    (X = true → ∃ (Y : Bool) (f : Y ⟶ X), R f)}
  pullback := by
    rintro X Y f D ⟨R, rfl, h⟩
    refine ⟨(R.pullback f).arrows, ⟨_, rfl, ?_⟩, ?_⟩
    · intro e
      subst Y
      have ex : X = true := top_unique (leOfHom f)
      subst X
      obtain ⟨Z, g, hg⟩ := h rfl
      exact ⟨Z, g, show R (g ≫ f) from (Subsingleton.elim g (g ≫ f)) ▸ hg⟩
    · intro Z g hg
      exact ⟨Z, 𝟙 Z, g ≫ f, hg, Category.id_comp _⟩

private def lower : Sieve (true : Bool) where
  arrows := fun {Y} _ => Y = false
  downward_closed := by
    intro Y Z f h g
    exact bot_unique ((leOfHom g).trans (le_of_eq h))

theorem OMA.solution : type_of% @OMA.S_mo_430049_c2.main := by
  constructor
  · intro C inst T _ A hA X R S h
    have hm : R ⊓ S ∈ T.toGrothendieck X := by
      apply Coverage.Saturate.transitive X R
      · exact T.mem_toGrothendieck_sieves_of_superset (le_refl R.arrows) h.1
      · intro Y f hf
        apply T.mem_toGrothendieck_sieves_of_superset _ (h.2 f hf)
        intro Z g hg
        exact ⟨R.downward_closed hf g, hg⟩
    refine ⟨?_, hm, (Presieve.isSheaf_coverage T A).mpr hA _
      (T.toGrothendieck.superset_covering inf_le_right hm)⟩
    intro Y k
    constructor
    · rintro ⟨hr, hs⟩
      exact ⟨Y, k, 𝟙 Y, hr, show S (𝟙 Y ≫ k) by simpa, Category.id_comp _⟩
    · rintro ⟨Z, f, g, hr, hs, rfl⟩
      exact ⟨R.downward_closed hr g, hs⟩
  · refine ⟨Bool, inferInstance, smallCover, ?_, (Functor.const _).obj Unit, ?_,
      true, lower, ⊥, ⟨?_, ?_⟩, ?_⟩
    · rintro X D ⟨R, e, _⟩
      exact ⟨R, e⟩
    · intro Y D _ x _
      exact ⟨(), fun _ _ _ => Subsingleton.elim (α := Unit) _ _, fun _ _ => Subsingleton.elim (α := Unit) _ _⟩
    · exact ⟨lower, rfl, fun _ => ⟨false, homOfLE bot_le, rfl⟩⟩
    · intro Y f hf
      exact ⟨_, rfl, fun e => False.elim (Bool.false_ne_true ((show Y = false from hf).symm.trans e))⟩
    · rintro ⟨R, e, h⟩
      obtain ⟨Y, f, hf⟩ := h rfl
      have hh : (lower ⊓ ⊥ : Sieve true).arrows f := e.symm ▸ (show R.arrows f from hf)
      exact hh.2
