import OMAReductions.R_oeis_a257938_R1_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a257938_R1_H1_R1_H1_R1.H2 := by
  intro m
  let grid := (Icc 1 (Nat.sqrt m)) ×ˢ (Icc 1 (Nat.log 2 m))
  let phi := fun t : ℕ × ℕ => t.1 ^ t.2
  have sub : (Icc 1 m).filter (fun x => IsPrimePow x ∧ ¬ x.Prime) ⊆ grid.image phi := by
    intro x hx
    obtain ⟨hi, hpp, hn⟩ := mem_filter.mp hx
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff x).mp hpp
    have h2 : 2 ≤ k := by
      by_contra! h
      rw [show k = 1 by omega, pow_one] at hn
      exact hn hp
    have hle := (mem_Icc.mp hi).2
    have hbase : p ≤ Nat.sqrt m := by
      rw [Nat.le_sqrt, ← sq]
      exact (Nat.pow_le_pow_right hp.pos h2).trans hle
    have hexp := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hp.two_le k).trans hle)
    exact mem_image.mpr ⟨(p,k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, hbase⟩, mem_Icc.mpr ⟨hk, hexp⟩⟩, rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [grid, Nat.card_Icc]
