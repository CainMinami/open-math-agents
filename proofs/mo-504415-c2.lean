import OMAStatements.S_mo_504415_c2
import Mathlib

namespace MO504415

open CategoryTheory MonoidalCategory OMA.S_mo_504415_c2

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalClosed C] [MonoidalClosed D] (L : C ⥤ D) (R : D ⥤ C) [L.Monoidal] (adj : L ⊣ R)

lemma wh_can2 (F : C) (G : D) :
    L.obj F ◁ can2 L R adj F G ≫ (ihom.ev (L.obj F)).app G =
      Functor.LaxMonoidal.μ L F _ ≫ L.map ((ihom.ev F).app (R.obj G)) ≫ adj.counit.app G := by
  rw [← MonoidalClosed.uncurry_eq, can2, MonoidalClosed.uncurry_curry]

lemma hs {X : C} {Y : D} (f : X ⟶ R.obj Y) : L.map f ≫ adj.counit.app Y = (adj.homEquiv X Y).symm f :=
  (adj.homEquiv_counit ..).symm

lemma ht {X : C} {Y : D} (f : L.obj X ⟶ Y) : L.map (adj.homEquiv X Y f) ≫ adj.counit.app Y = f := by
  rw [hs, Equiv.symm_apply_apply]

/-- the map whose two transposes give `can1` -/
abbrev g1 (F : C) (G : D) : L.obj (F ⊗ R.obj ((ihom (L.obj F)).obj G)) ⟶ G :=
  Functor.OplaxMonoidal.δ L F _ ≫ L.obj F ◁ adj.counit.app ((ihom (L.obj F)).obj G) ≫ (ihom.ev (L.obj F)).app G

lemma wh_can1 (F : C) (G : D) :
    F ◁ can1 L R adj F G ≫ (ihom.ev F).app (R.obj G) =
      adj.homEquiv (F ⊗ R.obj ((ihom (L.obj F)).obj G)) G (g1 L R adj F G) := by
  rw [← MonoidalClosed.uncurry_eq, can1, MonoidalClosed.uncurry_curry]

lemma tri (F : C) (G : D) : L.map (can1 L R adj F G) ≫ can2 L R adj F G = adj.counit.app _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    wh_can2, Functor.LaxMonoidal.μ_natural_right_assoc, ← L.map_comp_assoc, wh_can1,
    ht, g1, Functor.Monoidal.μ_δ_assoc]

/-- the inverse of `can1` -/
noncomputable def inv1 (F : C) (G : D) :
    (ihom F).obj (R.obj G) ⟶ R.obj ((ihom (L.obj F)).obj G) := adj.homEquiv _ _ (can2 L R adj F G)

lemma can2_eq (F : C) (G : D) :
    L.map (inv1 L R adj F G) ≫ adj.counit.app _ = can2 L R adj F G := by
  exact ht L R adj _

lemma one (F : C) (G : D) : can1 L R adj F G ≫ inv1 L R adj F G = 𝟙 _ := by
  apply (adj.homEquiv _ _).symm.injective
  rw [← hs, ← hs, L.map_comp, Category.assoc, can2_eq, tri]
  simp

lemma two (F : C) (G : D) : inv1 L R adj F G ≫ can1 L R adj F G = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_id_eq_ev, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, wh_can1, ← adj.homEquiv_naturality_left, g1, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, can2_eq, wh_can2, Functor.Monoidal.δ_μ_assoc]
  rw [Equiv.apply_eq_iff_eq_symm_apply, ← hs]

lemma iso1 (F : C) (G : D) : IsIso (can1 L R adj F G) := ⟨inv1 L R adj F G, one L R adj F G, two L R adj F G⟩

/-- `[1, G] ≅ G` -/
noncomputable def unitIhom : ihom (𝟙_ D) ≅ 𝟭 D :=
  ((ihom.adjunction (𝟙_ D)).ofNatIsoLeft (leftUnitorNatIso D)).rightAdjointUniq Adjunction.id

noncomputable def e (G : D) : (ihom (L.obj (𝟙_ C))).obj G ≅ G :=
  (MonoidalClosed.internalHom.mapIso (Functor.Monoidal.εIso L).op).app G ≪≫ unitIhom.app G

end MO504415

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_504415_c2.main := by
  intro C D _ _ _ _ _ _ L R _ adj
  refine ⟨MO504415.iso1 L R adj, MO504415.tri L R adj, ?_, ?_⟩
  · intro h
    have hc : ∀ G, IsIso (adj.counit.app G) := by
      intro G
      have h1 := h (𝟙_ C) G
      have h2 := MO504415.iso1 L R adj (𝟙_ C) G
      have h3 : IsIso (adj.counit.app ((ihom (L.obj (𝟙_ C))).obj G)) := by
        rw [← MO504415.tri L R adj]; infer_instance
      have h4 := adj.counit.naturality (MO504415.e L G).hom
      have h5 : adj.counit.app G = inv ((R ⋙ L).map (MO504415.e L G).hom) ≫ adj.counit.app _ ≫ (MO504415.e L G).hom := by
        rw [IsIso.eq_inv_comp, h4]; rfl
      rw [h5]; infer_instance
    have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
    exact ⟨adj.fullyFaithfulROfIsIsoCounit.full, adj.fullyFaithfulROfIsIsoCounit.faithful⟩
  · rintro ⟨_, _⟩ F G
    have h1 := MO504415.iso1 L R adj F G
    have h2 := MO504415.tri L R adj F G
    rw [← IsIso.eq_inv_comp] at h2
    rw [h2]; infer_instance
