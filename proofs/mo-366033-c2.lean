import OMAStatements.S_mo_366033_c2

open Finset
open scoped FinsetFamily

theorem OMA.solution : type_of% @OMA.S_mo_366033_c2.main := by
  intro n m r s K inst hs hsr hrm hmn h
  let A := ((univ : Finset (Fin n)).powersetCard r).filter (fun t => t ∈ K.faces)
  let B := (univ : Finset (Fin n)).powersetCard s
  have sized : (A : Set (Finset (Fin n))).Sized r := by
    intro t ht
    exact (mem_powersetCard.mp (mem_filter.mp (show t ∈ A from ht)).1).2
  have bound := kruskal_katona_lovasz_form (Nat.sub_le r s) hrm hmn sized h
  rw [show r - (r - s) = s by omega] at bound
  have sub : ∂^[r - s] A ⊆ B.filter (fun t => t ∈ K.faces) := by
    intro t ht
    obtain ⟨u, hu, htu, he⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp ht
    have hur : u.card = r := sized hu
    have hts : t.card = s := by omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hts⟩,
      (K.isRelLowerSet_faces (mem_filter.mp hu).2).2 htu (card_pos.mp (hts.symm ▸ hs))⟩
  have lower := bound.trans (card_le_card sub)
  have total : (B.filter (fun t => t ∈ K.faces)).card +
      (B.filter (fun t => t ∉ K.faces)).card = B.card :=
    card_filter_add_card_filter_not (fun t => t ∈ K.faces)
  have sizeB : B.card = n.choose s := by simp [B]
  change (B.filter (fun t => t ∉ K.faces)).card + m.choose s ≤ n.choose s
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right lower _).trans_eq (total.trans sizeB)
