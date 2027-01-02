import OMAStatements.S_mo_302298_c2
import Mathlib

namespace P302298
open CategoryTheory

section
variable {U : Type} (r : U → U → Prop) (e : Set U → U)

/-- Two chains in `U` built by simultaneous transfinite recursion. -/
noncomputable def p : Ordinal.{0} → U × U
  | a => (e {x | ∃ b, ∃ _ : b < a, r (p b).2 x}, e {x | ¬ ∃ b, ∃ _ : b < a, r x (p b).1})
termination_by a => a

lemma p1 (a : Ordinal.{0}) : (p r e a).1 = e {x | ∃ b, ∃ _ : b < a, r (p r e b).2 x} := by
  rw [p]
lemma p2 (a : Ordinal.{0}) : (p r e a).2 = e {x | ¬ ∃ b, ∃ _ : b < a, r x (p r e b).1} := by
  rw [p]

/-- No map from up-sets to `U` can reflect the order. -/
lemma cantor (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z)
    (he : ∀ S T : Set U, (∀ x y, r x y → x ∈ S → y ∈ S) → (∀ x y, r x y → x ∈ T → y ∈ T) →
      r (e S) (e T) → S ⊆ T) : False := by
  have up1 : ∀ a : Ordinal.{0}, ∀ x y, r x y → x ∈ {x | ∃ b, ∃ _ : b < a, r (p r e b).2 x} →
      y ∈ {x | ∃ b, ∃ _ : b < a, r (p r e b).2 x} := by
    rintro a x y h ⟨b, hb, h'⟩
    exact ⟨b, hb, ht _ _ _ h' h⟩
  have up2 : ∀ a : Ordinal.{0}, ∀ x y, r x y → x ∈ {x | ¬ ∃ b, ∃ _ : b < a, r x (p r e b).1} →
      y ∈ {x | ¬ ∃ b, ∃ _ : b < a, r x (p r e b).1} := by
    rintro a x y h h1 ⟨b, hb, h'⟩
    exact h1 ⟨b, hb, ht _ _ _ h h'⟩
  have key : ∀ a : Ordinal.{0}, ¬ ∃ b, ∃ _ : b < a, r (p r e b).2 (p r e a).2 := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rintro ⟨b, hb, h⟩
      rw [p2 r e a, p2 r e b] at h
      have h1 := he _ _ (up2 b) (up2 a) h
      have h2 : ∃ d, ∃ _ : d < b, r (p r e b).1 (p r e d).1 := by
        by_contra hc
        exact h1 hc ⟨b, hb, hr _⟩
      obtain ⟨d, hd, h3⟩ := h2
      rw [p1 r e b, p1 r e d] at h3
      exact ih d (hd.trans hb) (he _ _ (up1 b) (up1 d) h3 ⟨d, hd, hr _⟩)
  have lt : ∀ a b : Ordinal.{0}, b < a → (p r e a).1 ≠ (p r e b).1 := by
    intro a b hb h
    have h3 : r (p r e a).1 (p r e b).1 := h ▸ hr _
    rw [p1 r e a, p1 r e b] at h3
    exact key b (he _ _ (up1 a) (up1 b) h3 ⟨b, hb, hr _⟩)
  refine not_injective_of_ordinal (fun a => (p r e a).1) fun a b h => ?_
  rcases lt_trichotomy a b with h' | h' | h'
  · exact absurd h.symm (lt _ _ h')
  · exact h'
  · exact absurd h (lt _ _ h')
end

open Classical in
/-- The functor to the arrow category given by an up-set (constant if `S` is not an up-set). -/
noncomputable def toF {U : Type} [Category.{0} U] (S : Set U) : U ⥤ Fin 2 :=
  if h : ∀ x y : U, Nonempty (x ⟶ y) → x ∈ S → y ∈ S then
    { obj := fun x => if x ∈ S then 1 else 0
      map := fun {x y} f => homOfLE (by
        by_cases hx : x ∈ S
        · simp [hx, h x y ⟨f⟩ hx]
        · simp [hx])
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  else (Functor.const U).obj 0

open Classical in
lemma toF_obj {U : Type} [Category.{0} U] (S : Set U)
    (h : ∀ x y : U, Nonempty (x ⟶ y) → x ∈ S → y ∈ S) (x : U) :
    (toF S).obj x = if x ∈ S then 1 else 0 := by
  unfold toF
  rw [dif_pos h]

lemma part1 (U : Type) [Category.{0} U] : ¬ ∃ F : (U ⥤ Fin 2) ⥤ U, F.Full := by
  rintro ⟨F, hF⟩
  refine cantor (fun x y : U => Nonempty (x ⟶ y)) (fun S => F.obj (toF S)) (fun x => ⟨𝟙 x⟩)
    (fun x y z ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩) ?_
  rintro S T hS hT ⟨f⟩ x hx
  have h := leOfHom ((F.preimage f).app x)
  rw [toF_obj S hS, toF_obj T hT, if_pos hx] at h
  by_contra hc
  rw [if_neg hc] at h
  exact absurd h (by decide)

end P302298

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_302298_c2.main := by
  refine ⟨fun U _ => P302298.part1 U, ?_, ?_, ?_⟩
  · rintro K h2 hK ⟨U, hU, h⟩
    obtain ⟨F, hF⟩ := h _ (hK U _ hU h2)
    exact P302298.part1 U ⟨F, hF⟩
  · refine ⟨Σ C : Cat.{0, 0}, C, inferInstance, fun C _ => ?_⟩
    refine ⟨Sigma.incl (C := fun C : Cat.{0, 0} => (C : Type)) (Cat.of C),
      (show (Sigma.incl (C := fun C : Cat.{0, 0} => (C : Type)) (Cat.of C)).Full from
        ⟨fun ⟨f⟩ => ⟨f, rfl⟩⟩),
      (show (Sigma.incl (C := fun C : Cat.{0, 0} => (C : Type)) (Cat.of C)).Faithful from
        ⟨fun h => by injection h⟩), ?_⟩
    intro x y h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro U _ h hs
    let S := SmallModel.{0} U
    obtain ⟨F, hF, -⟩ := h (S ⥤ Fin 2)
    exact P302298.part1 S ⟨F ⋙ (equivSmallModel.{0} U).functor, inferInstance⟩
