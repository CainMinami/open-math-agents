import OMAStatements.S_mo_510329_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_510329_c2

namespace Comparison
variable {A : Type} [SmallCategory A] {C : Type 1} [Category.{0} C]
    [HasColimits C] (F : (Aᵒᵖ ⥤ Type) ⥤ C) (K : Aᵒᵖ ⥤ Type)

lemma criterion : ExactAt F K ↔
    Nonempty (IsColimit (F.mapCocone (Presheaf.tautologicalCocone K))) :=
  (colimit.isColimit _).nonempty_isColimit_iff_isIso_desc.symm

lemma presentation {J : Type} [SmallCategory J] (D : J ⥤ A) (c : Cocone (D ⋙ yoneda))
    (hc : IsColimit c) (hf : IsColimit (F.mapCocone c)) : ExactAt F c.pt := by
  let T := c.toCostructuredArrow ⋙ CostructuredArrow.pre D yoneda c.pt
  let _ : T.Final := Presheaf.final_toCostructuredArrow_comp_pre D hc
  exact (criterion F c.pt).2 ⟨Functor.Final.isColimitWhiskerEquiv T _ hf⟩

lemma retract {L : Aᵒᵖ ⥤ Type} (e : Retract K L) (h : ExactAt F L) : ExactAt F K := by
  obtain ⟨hL⟩ := (criterion F L).1 h
  apply (criterion F K).2
  refine ⟨{
    desc := fun s => F.map e.i ≫ hL.desc (s.whisker (CostructuredArrow.map e.r))
    fac := ?_
    uniq := ?_ }⟩
  · intro s j
    change F.map j.hom ≫ F.map e.i ≫ _ = _
    erw [← F.map_comp_assoc]
    let k := (CostructuredArrow.map e.i).obj j
    refine (hL.fac (s.whisker (CostructuredArrow.map e.r)) k).trans ?_
    change s.ι.app ((CostructuredArrow.map e.r).obj k) = _
    let leg : (yoneda.obj j.left ⟶ K) → (F.obj (yoneda.obj j.left) ⟶ s.pt) :=
      fun g => s.ι.app (CostructuredArrow.mk g)
    exact congrArg leg
      (show (j.hom ≫ e.i) ≫ e.r = j.hom by simp)
  · intro s m hm
    have eq : F.map e.r ≫ m = hL.desc (s.whisker (CostructuredArrow.map e.r)) := by
      refine hL.uniq (s.whisker (CostructuredArrow.map e.r)) (F.map e.r ≫ m) ?_
      intro j
      change F.map j.hom ≫ F.map e.r ≫ m = _
      erw [← F.map_comp_assoc]
      exact hm ((CostructuredArrow.map e.r).obj j)
    erw [← eq, ← F.map_comp_assoc, e.retract, F.map_id, Category.id_comp]

lemma representable (a : A) : ExactAt F (yoneda.obj a) := by
  let t : CostructuredArrow yoneda (yoneda.obj a) := CostructuredArrow.mk (𝟙 _)
  apply (criterion F _).2
  refine ⟨{ desc := fun s => s.ι.app t, fac := ?_, uniq := ?_ }⟩
  · intro s j
    let f : j ⟶ t := CostructuredArrow.homMk (yoneda.preimage j.hom)
      (by simp [t])
    have w := s.w f
    change F.map (yoneda.map (yoneda.preimage j.hom)) ≫ s.ι.app t = _ at w
    rw [yoneda.map_preimage] at w
    exact w
  · intro s m hm
    have w := hm t
    change F.map (𝟙 (yoneda.obj a)) ≫ m = _ at w
    erw [F.map_id, Category.id_comp] at w
    exact w

end Comparison

open Comparison

theorem OMA.solution : type_of% @OMA.S_mo_510329_c2.main := by
  intro A _ K
  constructor
  · intro C _ _ F
    constructor
    · intro h
      exact ⟨_, inferInstance, CostructuredArrow.proj yoneda K,
        Presheaf.tautologicalCocone K, ⟨Presheaf.isColimitTautologicalCocone K⟩,
        (criterion F K).1 h, ⟨⟨𝟙 K, 𝟙 K, Category.id_comp _⟩⟩⟩
    · rintro ⟨J, inst, D, c, ⟨hc⟩, ⟨hf⟩, ⟨e⟩⟩
      exact Comparison.retract F K e (presentation F D c hc hf)
  · constructor
    · intro h
      let G := coyoneda.obj (Opposite.op K)
      obtain ⟨hc⟩ := (criterion G K).1 (h (Type) G)
      obtain ⟨j, i, hi⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 K)
      exact ⟨j.left, ⟨⟨i, j.hom, hi⟩⟩⟩
    · rintro ⟨a, ⟨e⟩⟩ C _ _ F
      exact Comparison.retract F K e (Comparison.representable F a)
