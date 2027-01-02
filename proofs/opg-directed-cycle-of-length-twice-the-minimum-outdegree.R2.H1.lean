import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib



open Finset
open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R2.H1 := by
  classical
  intro V _ _ G _ k oriented _ degree
  suffices ∀ m ≤ 2 * k, HasDirectedPathOfLength G m from this _ le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨fun _ => Classical.arbitrary V, fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨p, hp, edges⟩ := ih (by omega)
    obtain ⟨w, hw, fresh⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image fun i : Fin m => p i.castSucc) (t := univ.filter (G.Adj (p (Fin.last m))))
      (card_image_le.trans_lt (by rw [card_fin]; exact hm.trans (degree _)))
    rw [mem_filter] at hw
    refine ⟨Fin.snoc p w, Fin.snoc_injective_of_injective hp fun ⟨i, h⟩ => ?_, Fin.lastCases ?_ fun j => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact oriented _ _ (h ▸ hw.2) (h ▸ hw.2)
      | cast j => exact fresh (mem_image.2 ⟨j, mem_univ _, h⟩)
    · simpa using hw.2
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using edges j
