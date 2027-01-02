import OMAStatements.S_mo_442447_c2

open OMA.S_mo_442447_c2

namespace StrictCuts
variable {P : Type} [PartialOrder P]

theorem lower (Y : Set P) : IsLowerSet (down Y) := by
  intro a b h hb y hy
  exact lt_of_le_of_lt h (hb y hy)

theorem extensive (X : Set P) : X ⊆ down (up X) :=
  fun x hx _ hy => hy x hx

theorem anti {X Y : Set P} (h : X ⊆ Y) : up Y ⊆ up X :=
  fun _ hy x hx => hy x (h hx)

theorem monoCl {X Y : Set P} (h : X ⊆ Y) : down (up X) ⊆ down (up Y) :=
  fun _ hx y hy => hx y (anti h hy)

def close (X : Set P) : Bar P :=
  ⟨down (up X), lower _, Set.Subset.antisymm
    (fun _ hx y hy => hx y (fun x h => h y hy)) (extensive _)⟩

theorem least {X : Set P} {B : Bar P} (h : X ⊆ B.val) : close X ≤ B := by
  change down (up X) ⊆ B.val
  exact (monoCl h).trans B.property.2.subset

def iso (P : Type) [PartialOrder P] : Bar P ≃o Concept P where
  toFun X := ⟨(X.val, OrderDual.toDual (up X.val)), rfl, X.property.2⟩
  invFun c := ⟨c.val.1, by
    constructor
    · exact c.property.2 ▸ lower (OrderDual.ofDual c.val.2)
    · rw [c.property.1, c.property.2]⟩
  left_inv _ := rfl
  right_inv c := Subtype.ext (Prod.ext rfl (congrArg OrderDual.toDual c.property.1))
  map_rel_iff' := ⟨fun h => h.1, fun h => ⟨h, anti h⟩⟩

end StrictCuts

open StrictCuts

theorem OMA.solution : type_of% @OMA.S_mo_442447_c2.main := by
  intro P inst
  refine ⟨⟨iso P, fun _ => rfl⟩, ?_, ?_⟩
  · intro S
    refine ⟨close (⋃ X ∈ S, X.val), ⟨?_, ?_⟩, rfl⟩
    · intro X hX x hx
      exact extensive (⋃ B ∈ S, B.val) (Set.mem_iUnion₂.mpr ⟨X, hX, hx⟩)
    · intro B hB
      apply least
      exact Set.iUnion₂_subset fun X hX => hB hX
  · intro S
    let A := ⋂ X ∈ S, X.val
    have sub : ∀ X ∈ S, A ⊆ X.val := fun X hX => Set.iInter₂_subset X hX
    have eq : (close A).val = A :=
      Set.Subset.antisymm (Set.subset_iInter₂ fun X hX => least (sub X hX)) (extensive A)
    refine ⟨close A, ⟨fun X hX => least (sub X hX), ?_⟩, eq⟩
    intro B hB
    change B.val ⊆ (close A).val
    rw [eq]
    exact Set.subset_iInter₂ fun X hX => hB hX
