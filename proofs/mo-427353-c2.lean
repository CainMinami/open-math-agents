import OMAStatements.S_mo_427353_c2
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_427353_c2

namespace Mo427353c2

universe v u

lemma freyd (C : Type u) [Category.{v} C] (Y : C) (h : HasProduct (fun _ : Arrow C => Y))
    (X : C) : Subsingleton (X ⟶ Y) := by
  classical
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  obtain ⟨f, g, hfg⟩ := hne
  let P : C := ∏ᶜ (fun _ : Arrow C => Y)
  let Φ : Set (Arrow C) → (X ⟶ P) := fun S => Pi.lift (fun a => if a ∈ S then f else g)
  have hΦ : Function.Injective Φ := by
    intro S T hST
    ext a
    have h1 : Φ S ≫ Pi.π (fun _ : Arrow C => Y) a = Φ T ≫ Pi.π (fun _ : Arrow C => Y) a := by
      rw [hST]
    simp only [Φ, Limits.Pi.lift_π] at h1
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp_all
  have hm : Function.Injective (fun k : (X ⟶ P) => Arrow.mk k) := by
    intro k l hkl
    exact Arrow.mk_injective _ _ hkl
  exact Function.cantor_injective _ (hm.comp hΦ)

/-- Finite sets `Fin n` with all functions: a small category. -/
def SmallFin : Type := ℕ

instance : SmallCategory SmallFin where
  Hom a b := Fin (show ℕ from a) → Fin (show ℕ from b)
  id _ := fun x => x
  comp f g := fun x => g (f x)

lemma smallFin_products : HasFiniteProducts SmallFin := by
  have h0 : HasTerminal SmallFin := by
    let T : SmallFin := (1 : ℕ)
    have hT : IsTerminal T := IsTerminal.ofUniqueHom (fun _ _ => (0 : Fin 1)) (fun _ _ => by
      funext x
      exact Subsingleton.elim (α := Fin 1) _ _)
    exact hT.hasTerminal
  have h2 : HasBinaryProducts SmallFin := by
    have : ∀ {X Y : SmallFin}, HasLimit (pair X Y) := by
      intro X Y
      let e : Fin (show ℕ from X) × Fin (show ℕ from Y) ≃ Fin ((show ℕ from X) * (show ℕ from Y)) :=
        finProdFinEquiv
      let P : SmallFin := ((show ℕ from X) * (show ℕ from Y) : ℕ)
      let p1 : P ⟶ X := fun z => (e.symm z).1
      let p2 : P ⟶ Y := fun z => (e.symm z).2
      refine ⟨⟨⟨BinaryFan.mk p1 p2, ?_⟩⟩⟩
      refine BinaryFan.isLimitMk (fun s => fun z => e (s.fst z, s.snd z)) ?_ ?_ ?_
      · intro s
        funext z
        change (e.symm (e _)).1 = _
        rw [e.symm_apply_apply]
      · intro s
        funext z
        change (e.symm (e _)).2 = _
        rw [e.symm_apply_apply]
      · intro s m h1 h2
        funext z
        change m z = e _
        rw [← e.symm_apply_eq]
        exact Prod.ext (congrFun h1 z) (congrFun h2 z)
    exact hasBinaryProducts_of_hasLimit_pair _
  exact hasFiniteProducts_of_has_binary_and_terminal

end Mo427353c2

open Mo427353c2 in
theorem OMA.solution : type_of% @OMA.S_mo_427353_c2.main := by
  refine ⟨fun C _ Y h X => freyd C Y h X, ?_, ⟨inferInstance, ?_⟩,
    SmallFin, inferInstance, smallFin_products, ?_⟩
  · intro C _
    constructor
    · intro h
      refine ⟨fun X Y => freyd C Y inferInstance X, fun J F => ⟨∏ᶜ F, ?_, ?_⟩⟩
      · exact fun j => ⟨Pi.π F j⟩
      · exact fun x hx => ⟨Pi.lift fun j => (hx j).some⟩
    · rintro ⟨ht, hm⟩
      refine ⟨fun J _ => ⟨fun F => ?_⟩⟩
      obtain ⟨m, h1, h2⟩ := hm J F.obj
      refine ⟨⟨⟨⟨m, ⟨fun j => (h1 j).some, ?_⟩⟩, ⟨fun s => (h2 _ fun j => ⟨s.π.app j⟩).some, ?_, ?_⟩⟩⟩⟩
      · intros
        exact (ht _ _).elim _ _
      · intros
        exact (ht _ _).elim _ _
      · intros
        exact (ht _ _).elim _ _
  · intro h
    have := (h Bool Bool).elim (TypeCat.ofHom id) (TypeCat.ofHom not)
    have := congrArg (fun k => k true) this
    simp at this
  · intro h
    have := (h (1 : ℕ) (2 : ℕ)).elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))
    have := congrFun this (0 : Fin 1)
    exact absurd this (by decide)
