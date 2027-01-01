import OMAStatements.S_mo_412187_c2

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CartesianMonoidalCategory

private theorem underCoproducts {C : Type 1} [Category.{0} C] [HasPushouts C] (X : C) :
    HasBinaryCoproducts (Under X) := by
  have : ∀ {A B : Under X}, HasColimit (pair A B) := by
    intro A B
    exact HasColimit.mk ⟨_, (colimit.isColimit (span A.hom B.hom)).pushoutCoconeEquivBinaryCofanFunctor⟩
  exact hasBinaryCoproducts_of_hasColimit_pair (Under X)

private theorem underSquare {C : Type 1} [Category.{0} C] {X : C}
    {A B : Under X} (s : BinaryCofan A B) (hs : IsColimit s) :
    IsPushout A.hom B.hom s.inl.right s.inr.right :=
  ⟨⟨s.inl.w.trans s.inr.w.symm⟩, ⟨hs.pushoutCoconeEquivBinaryCofanInverse⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_412187_c2.main := by
  intro C inst X
  constructor
  · intro h
    have : HasBinaryProducts (Over X) := Over.ConstructProducts.over_binaryProduct_of_pullback
    have : HasTerminal (Over X) := Over.over_hasTerminal X
    let : CartesianMonoidalCategory (Over X) :=
      ofChosenFiniteProducts (getLimitCone (Functor.empty (Over X)))
        (fun A B => getLimitCone (pair A B))
    refine ⟨inferInstance, fst, snd, ?_, ?_⟩
    · intro A B
      exact Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (fst A B) (snd A B)) (tensorProductIsBinaryProduct A B)
    · intro A B A' B' f g
      exact ⟨tensorHom_fst f g, tensorHom_snd f g⟩
  · intro h
    have := underCoproducts X
    refine ⟨monoidalOfHasFiniteCoproducts (Under X), fun _ _ => coprod.inl,
      fun _ _ => coprod.inr, ?_, ?_⟩
    · intro A B
      exact underSquare (BinaryCofan.mk coprod.inl coprod.inr) (coprodIsCoprod A B)
    · intro A B A' B' f g
      exact ⟨coprod.inl_map f g, coprod.inr_map f g⟩
