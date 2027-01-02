import OMAReductions.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a359256 OMA.R_oeis_a359256_R1

theorem OMA.solution : OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro d l w hd h75
  let f := fun i => d * (l / d + (i + 1))
  have inj : Function.Injective f := by
    intro i j he
    unfold f at he
    have he' := Nat.eq_of_mul_eq_mul_left hd he
    omega
  have sub : (range (w/75)).image f ⊆ (Icc l (l+w)).filter (fun x => d ∣ x) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have h₁ := Nat.mod_add_div l d
    have h₂ := Nat.mod_lt l hd
    have h₃ : d * (i+1) ≤ w := (Nat.mul_le_mul h75 (mem_range.mp hi)).trans (Nat.mul_div_le _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_, dvd_mul_right _ _⟩
    unfold f
    rw [Nat.mul_add]
    have : d ≤ d * (i+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h := card_le_card sub
  rwa [card_image_of_injective _ inj, card_range] at h
