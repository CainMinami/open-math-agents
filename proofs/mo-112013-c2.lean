import OMAStatements.S_mo_112013_c2

open CategoryTheory Bicategory OMA.S_mo_112013_c2

namespace SemiMorita
noncomputable section
variable {C : Type 1} [Bicategory.{0, 1} C] {A B D : C}
variable {M : A ⟶ B} {N : B ⟶ A} (v : N ≫ M ≅ 𝟙 B)

def reducePair (Y : B ⟶ D) : (N ≫ M) ≫ Y ≅ Y :=
  (v ▷ᵢ Y) ≪≫ λ_ Y

def regroup (M : A ⟶ B) (N : B ⟶ A) (Y : B ⟶ D) :
    (M ≫ N) ≫ M ≫ Y ≅ M ≫ (N ≫ M) ≫ Y :=
  (α_ M N (M ≫ Y)) ≪≫ (M ◁ᵢ (α_ N M Y).symm)

def act (Y : B ⟶ D) : (M ≫ N) ≫ M ≫ Y ≅ M ≫ Y :=
  regroup M N Y ≪≫ (M ◁ᵢ reducePair v Y)

-- The two contractions commute by naturality at the contraction itself.
lemma exchange (Y : B ⟶ D) :
    (reducePair v ((N ≫ M) ≫ Y)).hom ≫ (reducePair v Y).hom =
      (N ≫ M) ◁ (reducePair v Y).hom ≫ (reducePair v Y).hom := by
  generalize h : (reducePair v Y).hom = f
  conv_lhs => arg 1; unfold reducePair; dsimp [whiskerRightIso]
  conv_rhs => arg 2; rw [← h]; unfold reducePair; dsimp [whiskerRightIso]
  rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]

set_option maxHeartbeats 1600000 in
lemma compatible (Y : B ⟶ D) :
    (act v N).hom ▷ (M ≫ Y) ≫ (act v Y).hom =
      (α_ (M ≫ N) (M ≫ N) (M ≫ Y)).hom ≫ (M ≫ N) ◁ (act v Y).hom ≫ (act v Y).hom := by
  let w := (α_ (M ≫ N) (M ≫ N) (M ≫ Y)).hom ≫
    (M ≫ N) ◁ (regroup M N Y).hom ≫ (regroup M N ((N ≫ M) ≫ Y)).hom
  trans w ≫ M ◁ ((reducePair v ((N ≫ M) ≫ Y)).hom ≫ (reducePair v Y).hom)
  · dsimp [w, act, regroup, reducePair, whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [exchange]
  dsimp [w, act, regroup, whiskerLeftIso]
  bicategory

lemma transport {P : A ⟶ A} (mul : P ≫ P ≅ P) {Z X : A ⟶ D}
    (a : P ≫ Z ≅ Z)
    (h : mul.hom ▷ Z ≫ a.hom = (α_ P P Z).hom ≫ P ◁ a.hom ≫ a.hom)
    (e : Z ≅ X) : Firm P mul X := by
  refine ⟨(P ◁ᵢ e.symm) ≪≫ a ≪≫ e, ?_⟩
  change mul.hom ▷ X ≫ P ◁ e.inv ≫ a.hom ≫ e.hom =
    (α_ P P X).hom ≫ P ◁ (P ◁ e.inv ≫ a.hom ≫ e.hom) ≫ P ◁ e.inv ≫ a.hom ≫ e.hom
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← Category.assoc _ a.hom,
    h, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  bicategory

lemma test {P : A ⟶ A} {X : A ⟶ D} (e : P ≫ X ≅ X)
    (E : C) (U V : E ⟶ A) (f : U ⟶ V) (h : IsIso (f ▷ P)) : IsIso (f ▷ X) := by
  have eq : f ▷ X = U ◁ e.inv ≫ (α_ U P X).inv ≫ f ▷ P ▷ X ≫
      (α_ V P X).hom ≫ V ◁ e.hom := by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange,
      ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [eq]
  infer_instance

lemma classify (D : C) (v : N ≫ M ≅ 𝟙 B) : Classification M N D := by
  have forward (X : A ⟶ D) (h : Induced M X) : Firm (M ≫ N) (act v N) X := by
    obtain ⟨Y, ⟨e⟩⟩ := h
    exact transport _ (act v Y) (compatible v Y) e
  have back (X : A ⟶ D) (a : (M ≫ N) ≫ X ≅ X) : Induced M X :=
    ⟨N ≫ X, ⟨(α_ M N X).symm ≪≫ a⟩⟩
  have detect (X : A ⟶ D) (h : Induced M X) := test (forward X h).choose
  refine ⟨?_, ⟨act v N, compatible v N, ?_⟩, detect, ?_, ?_⟩
  · rintro Y Z ⟨e⟩
    exact ⟨(reducePair v Y).symm ≪≫ (α_ N M Y) ≪≫ (N ◁ᵢ e) ≪≫
      (α_ N M Z).symm ≪≫ reducePair v Z⟩
  · intro X
    exact not_congr ⟨forward X, fun h => back X h.choose⟩
  · intro q h X
    exact ⟨fun i => detect X i A _ _ q h, fun _h => back X (asIso (q ▷ X) ≪≫ λ_ X)⟩
  · intro q h X
    exact ⟨fun i => detect X i A _ _ q h, fun _h => back X ((asIso (q ▷ X)).symm ≪≫ λ_ X)⟩

end
end SemiMorita


theorem OMA.solution : type_of% @OMA.S_mo_112013_c2.main := by
  rintro R _ A B D M N ⟨v⟩
  exact @SemiMorita.classify (Mon (ModuleCat.{0} R)) Bimod.monBicategory A B M N D v
