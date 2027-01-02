import OMAReductions.R_oeis_a218830_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a218830_R1_H1_R1.H3 := by
  intro k m h
  let s := (Icc 1 ((m-1)/2)).filter fun q => q.Prime ∧ (m-2*q).Prime
  let q := fun i : Fin k => s.orderEmbOfFin rfl (Fin.castLE h i)
  refine ⟨fun i => (m-2*q i, q i), ?_, ?_⟩
  · intro i j he
    have eq : q i = q j := congrArg Prod.snd he
    have hh := (s.orderEmbOfFin rfl).injective eq
    have vv := congrArg Fin.val hh
    exact Fin.ext vv
  · intro i
    have hi : q i ∈ s := orderEmbOfFin_mem s rfl _
    obtain ⟨hmem,hq,hp⟩ := mem_filter.mp hi
    have hu := (mem_Icc.mp hmem).2
    exact ⟨hp,hq,show m = m-2*q i + 2*q i by omega⟩
