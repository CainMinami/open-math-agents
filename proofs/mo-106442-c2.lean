import OMAStatements.S_mo_106442_c2
open CategoryTheory MonoidalCategory OMA.S_mo_106442_c2

universe v u
namespace BraidTransport
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z : C}
  {γ : X ⊗ X ⟶ X ⊗ X}

private theorem intertwine (f : X ≅ Y) :
    (f.hom ⊗ₘ f.hom) ≫ transport f γ = γ ≫ (f.hom ⊗ₘ f.hom) := by
  unfold transport
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  simp

private theorem carry (f : X ≅ Y) (h : IsBraiding γ) :
    IsBraiding (transport f γ) := by
  have l : ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫ (transport f γ ⊗ₘ 𝟙 Y) =
      (γ ⊗ₘ 𝟙 X) ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, intertwine,
      Category.comp_id, Category.id_comp]
  have r : (f.hom ⊗ₘ f.hom ⊗ₘ f.hom) ≫ (𝟙 Y ⊗ₘ transport f γ) =
      (𝟙 X ⊗ₘ γ) ≫ (f.hom ⊗ₘ f.hom ⊗ₘ f.hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, intertwine,
      Category.comp_id, Category.id_comp]
  unfold IsBraiding at *
  apply (cancel_epi ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom)).mp
  simp only [reassoc_of% l, reassoc_of% r, r, associator_naturality_assoc,
    associator_inv_naturality_assoc, associator_naturality]
  exact (reassoc_of% h) _

private theorem obstruction (E) (h : IsCanonicalExtension γ E) (a : X ≅ X) :
    (a.hom ⊗ₘ a.hom) ≫ γ = γ ≫ (a.hom ⊗ₘ a.hom) := by
  have e := h.compatible X X ⟨a⟩ ⟨a⟩ a
  rw [h.extends_self] at e
  exact (congrArg ((a.hom ⊗ₘ a.hom) ≫ ·) e.symm).trans (intertwine a)

private theorem exampleSet :
    ∃ (X : Type) (γ : X ⊗ X ⟶ X ⊗ X),
      IsIso γ ∧ IsBraiding γ ∧ ¬ ∃ E, IsCanonicalExtension γ E := by
  let A := Bool × Bool
  let b : (A × A) ≃ (A × A) :=
    ⟨fun p => (p.2.swap, p.1), fun p => (p.2, p.1.swap), fun _ => rfl, fun _ => rfl⟩
  let a : A ≃ A :=
    ⟨fun p => (!p.1, p.2), fun p => (!p.1, p.2), by intro p; simp, by intro p; simp⟩
  refine ⟨A, b.toIso.hom, inferInstance, ?_, ?_⟩
  · unfold IsBraiding
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  · rintro ⟨E, h⟩
    have e := congrArg (fun k : (A × A) ⟶ (A × A) =>
      (k ((false, false), (false, false))).1.1) (obstruction E h a.toIso)
    exact Bool.noConfusion e

private theorem chain (f : X ≅ Y) (g : Y ≅ Z) :
    transport g (transport f γ) = transport (f ≪≫ g) γ := by
  simp only [transport, Iso.trans_inv, Iso.trans_hom, ← tensorHom_comp_tensorHom,
    Category.assoc]

private theorem same :
    transport (Iso.refl X) γ = γ := by
  simp [transport]

private theorem extend (h : IsBraiding γ)
    (fixed : ∀ a : X ≅ X, transport a γ = γ) :
    ∃ E, IsCanonicalExtension γ E := by
  have independent (T : C) (f g : X ≅ T) : transport f γ = transport g γ := by
    have e := congrArg (transport g) (fixed (f ≪≫ g.symm))
    rw [chain] at e
    simpa using e
  refine ⟨fun _ ht => transport (Classical.choice ht) γ, ?_, ?_, ?_⟩
  · exact fun _ _ => carry _ h
  · exact fixed _
  · intro Y Z hy hz f
    rw [chain]
    exact independent _ _ _

end BraidTransport
open BraidTransport

theorem OMA.solution : type_of% @OMA.S_mo_106442_c2.main := by
  refine ⟨?_, exampleSet⟩
  intro C cat mon X γ h
  have unique (E) (he : IsCanonicalExtension γ E) (Y : C) (f : X ≅ Y) :
      E Y ⟨f⟩ = transport f γ := by
    have e := he.compatible X Y ⟨Iso.refl X⟩ ⟨f⟩ f
    rw [he.extends_self] at e
    exact e.symm
  refine ⟨⟨?_, ?_⟩, unique, ?_⟩
  · rintro ⟨E, he⟩
    exact obstruction E he
  · intro comm
    apply extend h
    intro a
    apply (cancel_epi (a.hom ⊗ₘ a.hom)).mp
    rw [intertwine, comm a]
  · rintro Y ⟨f⟩
    constructor
    · intro ind
      apply extend h
      intro a
      have e := congrArg (transport f.symm) (ind (a ≪≫ f) f)
      rw [chain, chain] at e
      simpa [same] using e
    · rintro ⟨E, he⟩ g k
      exact (unique E he Y g).symm.trans (unique E he Y k)
