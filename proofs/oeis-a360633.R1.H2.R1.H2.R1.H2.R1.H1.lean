import OMAReductions.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A C U V H Z w k au cv da dc sub unq pay
  let T := H ∩ U
  let row := fun x : ℕ => Z.filter (fun z => ∃ b ∈ C, x*b = z)
  have dis : (↑T : Set ℕ).PairwiseDisjoint row := by
    intro x hx y hy ne
    rw [Function.onFun,disjoint_left]
    intro z zx zy
    obtain ⟨b,bm,e⟩ := (mem_filter.mp zx).2
    obtain ⟨c,cm,f⟩ := (mem_filter.mp zy).2
    exact ne (unq x (mem_inter.mp hx).2 b (cv bm) y (mem_inter.mp hy).2 c
      (cv cm) (e.trans f.symm)).1
  have total : T.card*k ≤ ∑ z ∈ Z, w z := by
    calc
      _ = ∑ _x ∈ T, k := by simp
      _ ≤ ∑ x ∈ T, ∑ z ∈ row x, w z := by
        apply sum_le_sum
        intro x hx
        obtain ⟨xh,xu⟩ := mem_inter.mp hx
        rcases pay x xh with ⟨b,bm,a,am,c,cm,e⟩|h
        · have eq := (unq x xu b (cv bm) a (au am) c (cv cm) e).1
          exact False.elim (disjoint_left.mp da xh (eq.symm ▸ am))
        exact h
      _ = ∑ z ∈ T.biUnion row, w z := (sum_biUnion dis).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro z hz
        obtain ⟨x,_,h⟩ := mem_biUnion.mp hz
        exact (mem_filter.mp h).1
  have incl : C ∪ (H \ T) ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with c|t
    · exact cv c
    obtain ⟨h,n⟩ := mem_sdiff.mp t
    exact (mem_union.mp (sub h)).resolve_left (fun u => n (mem_inter.mpr ⟨h,u⟩))
  have dj : Disjoint C (H \ T) := dc.symm.mono_right sdiff_subset
  have sz := card_le_card incl
  rw [card_union_of_disjoint dj] at sz
  have small : T ⊆ H := inter_subset_left
  have bound : C.card + H.card ≤ V.card + T.card := by
    have := card_sdiff_add_card_eq_card small
    omega
  have prod := Nat.mul_le_mul_right k bound
  rw [Nat.add_mul V.card] at prod
  exact prod.trans (Nat.add_le_add_left total _)

