import OMAStatements.S_mo_387137_c2

/- The unit and initial-object calculations adapt the proof of mo-387137. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace PointDisc

noncomputable section

variable {V : Type 1} [Category.{0} V] [MonoidalCategory V]

def unitComp {A B D : V} (e : A = 𝟙_ V) (e' : B = D) : A ⊗ B ⟶ D :=
  eqToHom e ▷ B ≫ (λ_ B).hom ≫ eqToHom e'

theorem unit_assoc {A B C D : V} (e : A = 𝟙_ V) (c : B ⊗ C ⟶ D) :
    (α_ A B C).inv ≫ (unitComp e rfl) ▷ C ≫ c = A ◁ c ≫ unitComp e rfl := by
  subst e
  simp [unitComp]

theorem unit_comp_id {A : V} (e : A = 𝟙_ V) :
    (ρ_ A).inv ≫ A ◁ eqToHom e.symm ≫ unitComp e rfl = 𝟙 A := by
  subst e
  simp [unitComp, unitors_equal]

theorem unit_id_comp {A B : V} (e : A = 𝟙_ V) :
    (λ_ B).inv ≫ eqToHom e.symm ▷ B ≫ unitComp e rfl = 𝟙 B := by
  subst e
  simp [unitComp]

def unit_init_left [HasInitial V] (hl : ∀ X : V, IsInitial ((⊥_ V) ⊗ X)) {I : V}
    (hI : IsInitial I) (X : V) : IsInitial (I ⊗ X) :=
  IsInitial.ofIso (hl X) (whiskerRightIso (initialIsInitial.uniqueUpToIso hI) X)

theorem build [HasInitial V] (hl : ∀ B : V, IsInitial ((⊥_ V) ⊗ B)) (S : Type) :
    ∃ C : EnrichedCategory V S, (∀ x, C.Hom x x = 𝟙_ V) ∧
      (∀ x y, x ≠ y → C.Hom x y = ⊥_ V) ∧
      (∀ x, IsIso (C.id x)) := by
  classical
  obtain ⟨H, hd, ho⟩ : ∃ H : S → S → V, (∀ x, H x x = 𝟙_ V) ∧
      (∀ x y, x ≠ y → H x y = ⊥_ V) :=
    ⟨fun x y => if x = y then 𝟙_ V else ⊥_ V, fun x => if_pos rfl, fun x y h => if_neg h⟩
  have hoi : ∀ x y, x ≠ y → IsInitial (H x y) := fun x y h =>
    (ho x y h).symm ▸ initialIsInitial
  refine ⟨{ Hom := H
            id := fun x => eqToHom (hd x).symm
            comp := fun x y z => if h : x = y then unitComp (by rw [h]; exact hd y) (by rw [h])
              else (unit_init_left hl (hoi x y h) (H y z)).to _
            id_comp := ?_
            comp_id := ?_
            assoc := ?_ }, hd, ho, fun x => by dsimp; infer_instance⟩
  · intro X Y
    simp only [↓reduceDIte]
    exact unit_id_comp (hd X)
  · intro X Y
    by_cases h : X = Y
    · subst h
      simp only [↓reduceDIte]
      exact unit_comp_id (hd X)
    · exact (hoi X Y h).hom_ext _ _
  · intro W X Y Z
    by_cases h : W = X
    · subst h
      simp only [↓reduceDIte]
      exact unit_assoc (hd W) _
    · exact (unit_init_left hl (hoi W X h) _).hom_ext _ _

variable {S : Type} [EnrichedCategory V S]

theorem free (hi : ∀ x : S, IsIso (eId V x))
    (ho : ∀ x y : S, x ≠ y → IsInitial (x ⟶[V] y))
    [HasInitial V] (hl : ∀ B : V, IsInitial ((⊥_ V) ⊗ B))
    (C : EnrichedCat.{0,1,0} V) :
    Function.Bijective (fun F : EnrichedFunctor V S C => F.obj) := by
  classical
  constructor
  · rintro ⟨f, a, ha, _⟩ ⟨g, b, hb, _⟩ (h : f = g)
    subst g
    have : a = b := by
      funext x y
      by_cases e : x = y
      · subst y
        exact (cancel_epi (eId V x)).mp ((ha x).trans (hb x).symm)
      · exact (ho x y e).hom_ext _ _
    subst b
    rfl
  · intro f
    let m : ∀ x y : S, (x ⟶[V] y) ⟶ (f x ⟶[V] f y) :=
      fun x y => if h : x = y then by
        subst y
        exact inv (eId V x) ≫ eId V (f x)
      else (ho x y h).to _
    have mid : ∀ x, eId V x ≫ m x x = eId V (f x) := by
      intro x
      simp [m]
    refine ⟨⟨f, m, mid, ?_⟩, rfl⟩
    intro x y z
    by_cases h : x = y
    · subst y
      apply (cancel_epi ((λ_ (x ⟶[V] z)).inv ≫ eId V x ▷ (x ⟶[V] z))).mp
      rw [Category.assoc, Category.assoc, e_id_comp_assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, mid, Category.id_comp,
        leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
    · exact (unit_init_left hl (ho x y h) _).hom_ext _ _

end
end PointDisc

theorem OMA.solution : type_of% @OMA.S_mo_387137_c2.main := by
  intro V _ _ _ hl
  classical
  choose E hd ho hi using PointDisc.build hl
  let D : V → EnrichedCat.{0,1,0} V := fun X => ⟨(𝟙_ V ⟶ X), E (𝟙_ V ⟶ X)⟩
  have univ (X : V) (C : EnrichedCat.{0,1,0} V) :
      let _ : EnrichedCategory V C := EnrichedCat.str V C
      Function.Bijective (fun F : EnrichedFunctor V (D X) C => F.obj) := by
    dsimp only
    apply PointDisc.free (hi (𝟙_ V ⟶ X)) _ hl C
    intro x y h
    exact (ho (𝟙_ V ⟶ X) x y h).symm ▸ initialIsInitial
  constructor
  · have lift (X Y : V) (f : X ⟶ Y) :
        ∃ F : EnrichedFunctor V (D X) (D Y), F.obj = fun x => x ≫ f :=
      (univ X (D Y)).surjective (fun x => x ≫ f)
    choose a ha using lift
    refine ⟨D, fun X => Equiv.refl (𝟙_ V ⟶ X), fun {X Y} => a X Y,
      fun X => hd _, fun X => ho _, ?_, ?_, ?_, univ⟩
    · intro X Y f x
      exact congrFun (ha X Y f) x
    · intro X
      apply (univ X (D X)).injective
      funext x
      change (a X X (𝟙 X)).obj x = x
      rw [ha]
      exact Category.comp_id (X := 𝟙_ V) (Y := X) x
    · intro X Y Z f g
      apply (univ X (D Z)).injective
      funext x
      change (a X Z (f ≫ g)).obj x = (a Y Z g).obj ((a X Y f).obj x)
      rw [ha, ha, ha]
      exact (Category.assoc (show 𝟙_ V ⟶ X from x) f g).symm
  · rintro Z hZ ⟨L, A, R, h⟩
    let B : EnrichedCat.{0,1,0} V := ⟨Empty, E Empty⟩
    let T := D (𝟙_ V)
    let _ : EnrichedCategory V (A Z) := EnrichedCat.str V (A Z)
    let F := (h T Z).1.some (hZ.from_ (L T))
    let G := (h B Z).2.some.symm (hZ.to_ (R B))
    exact Empty.elim (G.obj (F.obj (𝟙 (𝟙_ V))))
