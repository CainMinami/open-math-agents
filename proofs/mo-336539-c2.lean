import OMAStatements.S_mo_336539_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_336539_c2
open CategoryTheory.Preadditive

private theorem extendGraph {C : Type 1} [Category.{0} C] [HasPullbacks C]
    [Preadditive C] {A X : C} (s t : A ⟶ X) (e : X ⟶ A)
    (hs : e ≫ s = 𝟙 X) (ht : e ≫ t = 𝟙 X) :
    ∃! n : pullback t s ⟶ A, Laws s t e n := by
  let f := pullback.fst t s
  let g := pullback.snd t s
  let i := f ≫ t ≫ e
  have h : f ≫ t = g ≫ s := pullback.condition
  have ete : e ≫ t ≫ e = e := by rw [← Category.assoc, ht, Category.id_comp]
  refine ⟨f + g - i, ⟨hs, ht, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [i, sub_comp, add_comp, hs, h, f, g]
  · simp [i, sub_comp, add_comp, ht, f, g]
  · intro T a ha
    simp [i, f, g, comp_sub, comp_add, ete, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  · intro T a ha
    simp [i, f, g, comp_sub, comp_add, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  · intro T a b c p q r u
    simp only [i, f, g, comp_sub, comp_add, sub_comp, add_comp, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, ete]
    abel
  · intro n hn
    have it : i ≫ t = f ≫ t := by simp [i, ht]
    have is' : i ≫ s = f ≫ t := by simp [i, hs]
    have hi : i ≫ t = g ≫ s := it.trans h
    have H : pullback.lift f i is'.symm + pullback.lift i g hi -
        pullback.lift i i (it.trans is'.symm) = 𝟙 (pullback t s) := by
      apply pullback.hom_ext <;> simp [add_comp, sub_comp, pullback.lift_fst, pullback.lift_snd, f, g]
    have R := hn.2.2.2.2.2.1
    have L := hn.2.2.2.2.1
    have r : pullback.lift f i is'.symm ≫ n = f :=
      by simpa only [i, Category.assoc] using R _ f (by simp [hs])
    have l : pullback.lift i g hi ≫ n = g := by
      simpa [i, ← Category.assoc, ← h] using L _ g (by simp [ht])
    have d : pullback.lift i i (it.trans is'.symm) ≫ n = i := by
      simpa only [it, Category.assoc] using R _ i (by simp [hs])
    calc
      n = 𝟙 _ ≫ n := (Category.id_comp _).symm
      _ = _ := by rw [← H, sub_comp, add_comp, r, l, d]

theorem OMA.solution : type_of% @OMA.S_mo_336539_c2.main := by
  intro F A X s t e m hm
  apply extendGraph
  · rw [← F.map_comp, hm.1, F.map_id]
  · rw [← F.map_comp, hm.2.1, F.map_id]
