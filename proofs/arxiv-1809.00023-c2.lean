import OMAStatements.S_arxiv_1809_00023_c2
import Mathlib

namespace WB03F
open CategoryTheory Limits CategoryTheory.Functor

def Fd : ℕᵒᵖ × ℕ ⥤ Type where
  obj p := PLift (p.1.unop ≤ p.2)
  map f := TypeCat.ofHom fun h => ⟨le_trans (leOfHom f.1.unop) (le_trans h.down (leOfHom f.2))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma dom_empty (x : colimit (curry.obj (CategoryTheory.Prod.swap ℕ ℕᵒᵖ ⋙ Fd) ⋙ lim)) : False := by
  obtain ⟨i, y, -⟩ := Types.jointly_surjective' x
  have h := (limit.π ((curry.obj (CategoryTheory.Prod.swap ℕ ℕᵒᵖ ⋙ Fd)).obj i) (Opposite.op (i + 1)) y).down
  change i + 1 ≤ i at h
  omega

lemma col_sub (j : ℕᵒᵖ) (a b : colimit ((curry.obj Fd).obj j)) : a = b := by
  obtain ⟨i, x, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨i', y, rfl⟩ := Types.jointly_surjective' b
  apply (Types.FilteredColimit.colimit_eq_iff _).mpr
  refine ⟨max i i', homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
  exact (PLift.down_inj).mp rfl

lemma cod_ne : Nonempty (limit (curry.obj Fd ⋙ colim)) := by
  refine ⟨Types.Limit.mk (curry.obj Fd ⋙ colim)
    (fun j => colimit.ι ((curry.obj Fd).obj j) j.unop (⟨le_refl _⟩ : PLift (j.unop ≤ j.unop))) ?_⟩
  intro j j' f
  exact col_sub j' _ _

end WB03F

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_00023_c2.main := by
  refine ⟨fun J K _ _ _ _ F => ?_, ⟨WB03F.Fd, fun hs => ?_⟩⟩
  · exact ⟨CategoryTheory.Limits.colimitLimitToLimitColimit_injective F,
      CategoryTheory.Limits.colimitLimitToLimitColimit_surjective F⟩
  · obtain ⟨y⟩ := WB03F.cod_ne
    obtain ⟨x, -⟩ := hs y
    exact (WB03F.dom_empty x).elim
