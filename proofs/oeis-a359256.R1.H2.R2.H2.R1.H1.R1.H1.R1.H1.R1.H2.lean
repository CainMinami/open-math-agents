import OMAReductions.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a359256 OMA.R_oeis_a359256_R1

theorem OMA.solution : OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k N nd pos
  let s := (terms k).toFinset
  let t := s.filter fun x => ¬ N < x
  have hsub : t ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨pos x (List.mem_toFinset.mp hx), le_of_not_gt hb⟩
  have he : Icc 1 N \ (terms k).toFinset = Icc 1 N \ t := by
    ext x
    simp only [t,s,mem_sdiff,mem_Icc,mem_filter]
    grind
  have hcard : (Icc 1 N).card = N := by simp [Nat.card_Icc]
  have hlen : s.card = k+2 := (List.toFinset_card_of_nodup nd).trans (length_terms k)
  have h := card_filter_add_card_filter_not (s := s) (fun x => N < x)
  have hl := card_le_card hsub
  rw [he, card_sdiff_of_subset hsub]
  change (Icc 1 N).card - t.card + (k+2) = N + (s.filter (fun x => N < x)).card
  change (s.filter (fun x => N < x)).card + t.card = s.card at h
  omega
