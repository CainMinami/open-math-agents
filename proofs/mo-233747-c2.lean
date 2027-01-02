import OMAStatements.S_mo_233747_c2
import Mathlib

namespace P233747
open CategoryTheory Limits OMA.S_mo_233747_c2

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D]

/-- orthogonality passes through an adjunction -/
lemma orth_adj {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {X Y : D} (e : X ⟶ Y) {Z W : C} (m : Z ⟶ W) :
    Orth (F.map e) m ↔ Orth e (G.map m) := by
  constructor
  · intro h u v huv
    obtain ⟨d, ⟨h1, h2⟩, hu⟩ := h ((adj.homEquiv _ _).symm u) ((adj.homEquiv _ _).symm v) (by
      rw [← adj.homEquiv_naturality_left_symm, huv, adj.homEquiv_naturality_right_symm])
    refine ⟨adj.homEquiv _ _ d, ⟨?_, ?_⟩, ?_⟩
    · rw [← adj.homEquiv_naturality_left, h1, Equiv.apply_symm_apply]
    · rw [← adj.homEquiv_naturality_right, h2, Equiv.apply_symm_apply]
    · rintro d' ⟨h3, h4⟩
      rw [← Equiv.symm_apply_eq]
      refine hu _ ⟨?_, ?_⟩
      · rw [← adj.homEquiv_naturality_left_symm, h3]
      · rw [← adj.homEquiv_naturality_right_symm, h4]
  · intro h u v huv
    obtain ⟨d, ⟨h1, h2⟩, hu⟩ := h (adj.homEquiv _ _ u) (adj.homEquiv _ _ v) (by
      rw [← adj.homEquiv_naturality_left, huv, adj.homEquiv_naturality_right])
    refine ⟨(adj.homEquiv _ _).symm d, ⟨?_, ?_⟩, ?_⟩
    · rw [← adj.homEquiv_naturality_left_symm, h1, Equiv.symm_apply_apply]
    · rw [← adj.homEquiv_naturality_right_symm, h2, Equiv.symm_apply_apply]
    · rintro d' ⟨h3, h4⟩
      rw [Equiv.eq_symm_apply]
      refine hu _ ⟨?_, ?_⟩
      · rw [← adj.homEquiv_naturality_left, h3]
      · rw [← adj.homEquiv_naturality_right, h4]

lemma orth_comp {X Y Y' Z W : C} (e : X ⟶ Y) (e' : Y ⟶ Y') (m : Z ⟶ W) (h : Orth e m)
    (h' : Orth e' m) : Orth (e ≫ e') m := by
  intro u v huv
  obtain ⟨d, ⟨h1, h2⟩, hu⟩ := h u (e' ≫ v) (by rw [← huv, Category.assoc])
  obtain ⟨d', ⟨h1', h2'⟩, hu'⟩ := h' d v h2.symm
  refine ⟨d', ⟨by rw [Category.assoc, h1', h1], h2'⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  refine hu' k ⟨hu _ ⟨by rw [← hk, Category.assoc], by rw [Category.assoc, hk']⟩, hk'⟩

lemma orth_id {X Z W : C} (m : Z ⟶ W) : Orth (𝟙 X) m := fun u v h =>
  ⟨u, ⟨Category.id_comp _, by rw [← h, Category.id_comp]⟩, fun d hd => by
    rw [← hd.1, Category.id_comp]⟩

lemma orth_of_epi {X Y Z W : C} (e : X ⟶ Y) [Epi e] {f g : W ⟶ Z} [HasEqualizer f g] :
    Orth e (equalizer.ι f g) := by
  intro u v h
  have hv : v ≫ f = v ≫ g := by
    rw [← cancel_epi e, ← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
      equalizer.condition]
  refine ⟨equalizer.lift v hv, ⟨?_, equalizer.lift_ι _ _⟩, ?_⟩
  · rw [← cancel_mono (equalizer.ι f g), Category.assoc, equalizer.lift_ι, h]
  · rintro d ⟨-, hd⟩
    rw [← cancel_mono (equalizer.ι f g), hd, equalizer.lift_ι]
end

end P233747

open CategoryTheory Limits OMA.S_mo_233747_c2 P233747 in
theorem OMA.solution : type_of% @OMA.S_mo_233747_c2.main := by
  intro A B C _ _ _ T G K adjG adjK E M U V hEM hUV
  have hEid : ∀ a : A, E (𝟙 a) := fun a => by rw [hEM.1]; exact fun _ _ m _ => orth_id m
  have hUid : ∀ b : B, U (𝟙 b) := fun b => by rw [hUV.1]; exact fun _ _ m _ => orth_id m
  have key : ∀ ⦃X Y : C⦄ (m : X ⟶ Y), rightOrth (tensorClass T E U) m ↔
      (∀ b, M ((G b).map m)) ∧ ∀ a, V ((K a).map m) := by
    intro X Y m
    constructor
    · intro h
      constructor
      · intro b
        rw [hEM.2.1]
        intro a a' e he
        rw [← orth_adj (adjG b)]
        have := h _ (tensorClass.mk e (𝟙 b) he (hUid b))
        rwa [CategoryTheory.Functor.map_id, Category.comp_id] at this
      · intro a
        rw [hUV.2.1]
        intro b b' u hu
        rw [← orth_adj (adjK a)]
        have := h _ (tensorClass.mk (𝟙 a) u (hEid a) hu)
        rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at this
    · rintro ⟨h1, h2⟩ _ _ _ ⟨e, u, he, hu⟩
      refine orth_comp _ _ _ ?_ ?_
      · have := h1
        rw [hEM.2.1] at this
        exact (orth_adj (adjG _) e m).2 (this _ e he)
      · have := h2
        rw [hUV.2.1] at this
        exact (orth_adj (adjK _) u m).2 (this _ u hu)
  refine ⟨key, ?_, ?_⟩
  · intro _ hE hU X Y l hl
    constructor
    intro Z s t hst
    have hmem : rightOrth (tensorClass T E U) (equalizer.ι s t) := by
      rintro _ _ _ (@⟨a, a', b, b', e, u, he, hu⟩)
      have h1 := hE e he
      have h2 := hU u hu
      have h3 : Epi ((T.flip.obj b).map e) :=
        have := (adjG b).isLeftAdjoint
        inferInstance
      have h4 : Epi ((T.obj a').map u) :=
        have := (adjK a').isLeftAdjoint
        inferInstance
      exact orth_comp _ _ _ (@orth_of_epi _ _ _ _ _ _ _ h3 _ _ _) (@orth_of_epi _ _ _ _ _ _ _ h4 _ _ _)
    obtain ⟨d, ⟨-, hd⟩, -⟩ := hl _ hmem (equalizer.lift l hst) (𝟙 Y) (by
      rw [equalizer.lift_ι, Category.comp_id])
    rw [← Category.id_comp s, ← Category.id_comp t, ← hd, Category.assoc, Category.assoc,
      equalizer.condition]
  · intro hsep hmono X Y m hm
    obtain ⟨h1, h2⟩ := (key m).1 hm
    constructor
    intro Z s t hst
    refine hsep _ _ fun a b h => ?_
    have hst' : (h ≫ s) ≫ m = (h ≫ t) ≫ m := by rw [Category.assoc, Category.assoc, hst]
    rcases hmono with hM | hV
    · have := hM _ (h1 b)
      apply ((adjG b).homEquiv a X).injective
      rw [← cancel_mono ((G b).map m)]
      erw [← (adjG b).homEquiv_naturality_right, ← (adjG b).homEquiv_naturality_right]
      exact congrArg _ hst'
    · have := hV _ (h2 a)
      apply ((adjK a).homEquiv b X).injective
      rw [← cancel_mono ((K a).map m), ← (adjK a).homEquiv_naturality_right,
        ← (adjK a).homEquiv_naturality_right, hst']
