import OMAReductions.R_oeis_a293663_R1_H3_R1
import Mathlib

open OMA.S_oeis_a293663

theorem OMA.solution : OMA.R_oeis_a293663_R1_H3_R1.H2 := by
  intro w v a b t hw hv
  have canon (s : List ℕ) (hs : s.Perm (b :: List.replicate t a)) :
      List.IsRotated s (b :: List.replicate t a) := by
    obtain ⟨u,z,he⟩ := List.append_of_mem (hs.mem_iff.mpr (by simp : b ∈ b :: List.replicate t a))
    subst s
    have hp := (List.rotate_perm (u ++ b :: z) u.length).trans hs
    rw [List.rotate_append_length_eq, List.cons_append] at hp
    have ht := hp.cons_inv
    have hl := ht.length_eq
    rw [List.length_replicate] at hl
    have hz : z ++ u = List.replicate (z ++ u).length a :=
      List.eq_replicate_length.mpr (fun x hx => (List.mem_replicate.mp (ht.mem_iff.mp hx)).2)
    rw [hl] at hz
    exact ⟨u.length, by rw [List.rotate_append_length_eq, List.cons_append, hz]⟩
  exact (canon w hw).trans (canon v (hv.trans hw)).symm
