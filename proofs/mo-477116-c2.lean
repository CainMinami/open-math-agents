import OMAStatements.S_mo_477116_c2
import Mathlib

open CategoryTheory OMA.S_mo_477116_c2

namespace RelKan

variable {M : Type} [CommMonoid M]

lemma comp_lab {X Y Z : Ops M} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.n) :
    (f ≫ g).2 k = g.2 k * ∏ j, if g.1 j = some k then f.2 j else 1 := rfl

lemma comp_map {X Y Z : Ops M} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.n) :
    (f ≫ g).1 i = (f.1 i).bind g.1 := rfl

lemma lift_map {X Y : Ops M} (f : (q M).obj X ⟶ (q M).obj Y) (φ : X ⟶ Y)
    (h : (q M).IsHomLift f φ) : φ.1 = f := (IsHomLift.eq_of_isHomLift (q M) f φ).symm

lemma lift_of {X Y : Ops M} (f : (q M).obj X ⟶ (q M).obj Y) (φ : X ⟶ Y) (h : φ.1 = f) :
    (q M).IsHomLift f φ := by
  subst h; exact (inferInstance : (q M).IsHomLift ((q M).map φ) φ)

lemma cocart (X : Ops M) (S : FinStar) (f : (q M).obj X ⟶ S) :
    ∃ (Y : Ops M) (φ : X ⟶ Y), (q M).IsStronglyCocartesian f φ := by
  let Y : Ops M := ⟨S.n⟩
  let φ : X ⟶ Y := (f, fun _ => 1)
  have : (q M).IsHomLift f φ := lift_of (Y := Y) f φ rfl
  refine ⟨Y, φ, { universal_property' := ?_ }⟩
  intro b' g φ' hφ'
  have h1 : φ'.1 = f ≫ g := lift_map (X := X) (Y := b') (f ≫ g) φ' hφ'
  refine ⟨((g, φ'.2) : Y ⟶ b'), ⟨lift_of (X := Y) g _ rfl, ?_⟩, ?_⟩
  · refine Prod.ext h1.symm (funext fun k => ?_)
    rw [comp_lab]; simp [φ]
  · rintro χ ⟨h2, h3⟩
    refine Prod.ext (lift_map (X := Y) g χ h2) (funext fun k => ?_)
    have h4 := congrArg (fun ψ : X ⟶ b' => ψ.2 k) h3
    simp only [comp_lab] at h4
    rw [← h4]; simp [φ]

/-- multiplication by `a` on the underlying category -/
def beta (a : M) : (Functor.Fiber.fiberInclusion : (q M).Fiber ⟨1⟩ ⥤ Ops M) ⋙ 𝟭 (Ops M) ⟶
    (Functor.Fiber.fiberInclusion : (q M).Fiber ⟨1⟩ ⥤ Ops M) ⋙ 𝟭 (Ops M) where
  app X := ((fun i => some i, fun _ => a) : X.1 ⟶ X.1)
  naturality := by
    rintro ⟨⟨n⟩, hn⟩ ⟨⟨m⟩, hm⟩ φ
    obtain rfl : n = 1 := congrArg FinStar.n hn
    obtain rfl : m = 1 := congrArg FinStar.n hm
    let ψ : (Fin 1 → Option (Fin 1)) × (Fin 1 → M) := φ.1
    have h1 : ψ.1 = fun i => some i := lift_map (X := ⟨1⟩) (Y := ⟨1⟩) (𝟙 _) φ.1 φ.2
    refine Prod.ext (funext fun (i : Fin 1) => ?_) (funext fun (k : Fin 1) => ?_)
    · change (ψ.1 i).bind (fun i => some i) = (some i).bind ψ.1
      rw [h1]
    · change a * (∏ j : Fin 1, if some j = some k then ψ.2 j else 1) =
        ψ.2 k * ∏ j : Fin 1, if ψ.1 j = some k then a else 1
      rw [h1]; simp [mul_comm, Subsingleton.elim k 0]

lemma trivial_of_kan (h : IsRelativeRightKan (q M)
    (Functor.Fiber.fiberInclusion : (q M).Fiber ⟨1⟩ ⥤ Ops M) (𝟭 (Ops M))) (a : M) : a = 1 := by
  obtain ⟨γ, ⟨-, h2⟩, -⟩ := h (𝟭 _) rfl (beta a) (fun X => rfl)
  let X₁ : (q M).Fiber ⟨1⟩ := ⟨⟨1⟩, rfl⟩
  have h3 : γ.app (⟨1⟩ : Ops M) = ((fun i => some i, fun _ => a) : (⟨1⟩ : Ops M) ⟶ ⟨1⟩) :=
    congrArg (fun δ => δ.app X₁) h2
  let z : (⟨0⟩ : Ops M) ⟶ ⟨1⟩ := (fun i => i.elim0, fun _ => 1)
  have h4 := γ.naturality z
  have h5 := congrArg (fun ψ : (⟨0⟩ : Ops M) ⟶ ⟨1⟩ => ψ.2 (0 : Fin 1)) h4
  simp only [Functor.id_obj, Functor.id_map] at h5
  rw [comp_lab, comp_lab, h3] at h5
  simpa [z] using h5

lemma kan_of_trivial [Subsingleton M] : IsRelativeRightKan (q M)
    (Functor.Fiber.fiberInclusion : (q M).Fiber ⟨1⟩ ⥤ Ops M) (𝟭 (Ops M)) := by
  intro G hG β hβ
  have faith : ∀ {X Y : Ops M} (f g : X ⟶ Y), (q M).map f = (q M).map g → f = g := fun f g h =>
    Prod.ext h (Subsingleton.elim _ _)
  let γ : G ⟶ 𝟭 (Ops M) :=
    { app := fun X => ((eqToHom (Functor.congr_obj hG X) : (q M).obj (G.obj X) ⟶ (q M).obj X), fun _ => 1)
      naturality := by
        intro X Y f
        apply faith
        rw [Functor.map_comp, Functor.map_comp]
        have h1 := Functor.congr_hom hG f
        simp only [Functor.comp_map] at h1
        rw [h1]
        change (eqToHom (Functor.congr_obj hG X) ≫ (q M).map ((𝟭 (Ops M)).map f) ≫
          eqToHom (Functor.congr_obj hG Y).symm) ≫ eqToHom (Functor.congr_obj hG Y) =
          eqToHom (Functor.congr_obj hG X) ≫ (q M).map ((𝟭 (Ops M)).map f)
        simp }
  have hγ : ∀ X, (q M).map (γ.app X) = eqToHom (Functor.congr_obj hG X) := fun X => rfl
  refine ⟨γ, ⟨hγ, ?_⟩, ?_⟩
  · ext X
    apply faith
    exact (hγ _).trans (hβ X).symm
  · rintro δ ⟨h1, -⟩
    ext X
    apply faith
    exact (h1 X).trans (hγ X).symm

end RelKan

theorem OMA.solution : type_of% @OMA.S_mo_477116_c2.main := by
  intro M _
  refine ⟨RelKan.cocart, fun h => ?_, fun h => RelKan.kan_of_trivial⟩
  exact ⟨fun a b => (RelKan.trivial_of_kan h a).trans (RelKan.trivial_of_kan h b).symm⟩
