import OMAStatements.S_mo_453910_c2
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_453910_c2
private theorem laws (D : Scheme.{0}) : IndexedLaws D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U A
    ext x
    simp [pull]
  · intro U V R a b A
    ext x
    simp [pull]
  · intro U V a A B
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h x hx
      exact h ⟨x, hx, rfl⟩
    · rintro h y ⟨x, hx, rfl⟩
      exact h hx
    · intro h y hy x e
      apply h
      change x ≫ a ∈ B
      rwa [e]
    · intro h x hx
      exact h hx x rfl
  · intro Z U T S q g f p
    have left : CommSq q g f p → ∀ A : Fibre D T, ExchangeL q g f p A := by
      rintro sq A x ⟨z, hz, rfl⟩
      exact ⟨z ≫ g, hz, by simp only [Category.assoc, sq.w]⟩
    constructor
    · intro sq
      refine ⟨left sq, ?_⟩
      intro B t ht z e
      exact ht (z ≫ q) (by rw [Category.assoc, sq.w, ← Category.assoc, e])
    · intro pb
      constructor
      · intro A
        apply Set.Subset.antisymm (left pb.toCommSq A)
        rintro x ⟨t, ht, e⟩
        refine ⟨pb.lift x t e.symm, ?_, pb.lift_fst _ _ _⟩
        change pb.lift x t e.symm ≫ g ∈ A
        rwa [pb.lift_snd]
      · rintro C s ⟨t, ht, rfl⟩ x e
        exact ⟨pb.lift x t e, ht _ (pb.lift_snd _ _ _), pb.lift_fst _ _ _⟩

theorem OMA.solution : type_of% @OMA.S_mo_453910_c2.main := by
  rintro S ⟨s⟩
  let T := S ⨿ S
  let p : T ⟶ S := coprod.desc (𝟙 S) (𝟙 S)
  let a : S ⟶ T := coprod.inl
  let b : S ⟶ T := coprod.inr
  have ne : a ≠ b := fun h => inl_ne_inr S S s s (congrArg (fun k : S ⟶ T => k s) h)
  have eq : a ≫ p = b ≫ p := (coprod.inl_desc _ _).trans (coprod.inr_desc _ _).symm
  have sm : Smooth p := by
    let : IsZariskiLocalAtSource @Smooth.{0} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := @RingHom.Smooth)
    refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0}) (f := p)
      (coprodOpenCover.{0,0} S S) ?_
    intro i
    cases i
    · change Smooth ((coprod.inl : S ⟶ S ⨿ S) ≫ coprod.desc (𝟙 S) (𝟙 S))
      rw [coprod.inl_desc]
      infer_instance
    · change Smooth ((coprod.inr : S ⟶ S ⨿ S) ≫ coprod.desc (𝟙 S) (𝟙 S))
      rw [coprod.inr_desc]
      infer_instance
  refine ⟨laws S, T, p, sm, inferInstance, .of_vert_isIso ⟨by simp⟩,
    .of_vert_isIso ⟨rfl⟩, ⟨rfl⟩, ?_, {a}, ?_, ?_⟩
  · intro pb
    exact ne ((pb.lift_fst a b eq).symm.trans (pb.lift_snd a b eq))
  · intro h
    have hb : b ∈ pull p (sharp p ({a} : Fibre S T)) := ⟨a, rfl, eq⟩
    have bad := h hb
    simp [sharp, pull, Ne.symm ne] at bad
  · intro h
    have ha : a ∈ push (𝟙 T) ({a} : Fibre S T) := by simp [push]
    have bad := h (show a ≫ p ∈ sharp p (push (𝟙 T) ({a} : Fibre S T)) from
      ⟨a, ha, rfl⟩) b eq.symm
    exact ne.symm (by simpa [sharp] using bad)
