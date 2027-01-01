import OMAStatements.S_mo_78405_c2

namespace OMA.S_mo_78405_c2
open CategoryTheory
variable {V : Type} [Quiver.{0} V] {x y z : V}

private def record : {y : V} → Quiver.Path x y → List (Step V)
  | _, .nil => []
  | _, .cons p e => record p ++ [⟨_,_,e⟩]

private theorem legalRecord (p : Quiver.Path x y) : Legal x y (record p) := by
  induction p with
  | nil => exact .empty
  | cons p e ih => exact .append ih e

private theorem faithful (p : Quiver.Path x y) :
    ∀ q : Quiver.Path x y, record p = record q → p = q := by
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons q e => simp [record] at h
  | cons p e ih =>
    intro q h
    cases q with
    | nil => simp [record] at h
    | cons q f =>
      simp only [record] at h
      have hs := List.append_inj' h rfl
      have he := List.cons.inj hs.2 |>.1
      cases he
      rw [ih q hs.1]

private theorem full {l : List (Step V)} (h : Legal x y l) :
    ∃ p : Quiver.Path x y, record p = l := by
  induction h with
  | empty => exact ⟨.nil, rfl⟩
  | append h e ih =>
    obtain ⟨p,rfl⟩ := ih
    exact ⟨p.cons e, rfl⟩

private theorem concat (p : Quiver.Path x y) (q : Quiver.Path y z) :
    record (p.comp q) = record p ++ record q := by
  induction q with
  | nil => simp [record]
  | cons q e ih => simp [record, ih]

private theorem free (W : Type) [Quiver.{0} W] : FreePresentation W := by
  constructor
  · let encode (a b : W) (p : Quiver.Path a b) : Sequence a b := ⟨record p, legalRecord p⟩
    have bij (a b : W) : Function.Bijective (encode a b) := by
      constructor
      · exact fun p q h => faithful p q (congrArg Subtype.val h)
      · rintro ⟨l,h⟩
        obtain ⟨p,hp⟩ := full h
        exact ⟨p, Subtype.ext hp⟩
    exact ⟨fun a b => Equiv.ofBijective _ (bij a b), fun _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ p q => concat p q⟩
  · intro C inst f
    exact ⟨Paths.lift f, Paths.lift_spec f, Paths.lift_unique f⟩

end OMA.S_mo_78405_c2

open OMA.S_mo_78405_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_78405_c2.main :=
  ⟨free Diagram, fun W _ => free W⟩
