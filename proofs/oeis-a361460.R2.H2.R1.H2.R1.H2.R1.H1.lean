import OMAReductions.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a361460_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp S nz miss
  let T := Icc 1 (p-2)
  let f : ℕ → ℕ := fun r => r%p
  let g : ℕ → ℕ := fun i => (S.filter fun r => f r = i).card
  have hm : ∀ q ∈ S, f q ∈ T := by
    intro q hq
    have h₀ := Nat.mod_lt q (by omega : 0 < p)
    have h₁ := mt Nat.dvd_iff_mod_eq_zero.mpr (nz q hq)
    have h₂ : q%p + 1 ≠ p := by
      intro e
      apply miss q hq
      refine ⟨q/p+1, ?_⟩
      rw [mul_add, mul_one]
      have := Nat.mod_add_div q p
      omega
    exact mem_Icc.mpr (by unfold f; omega)
  have c : ∑ i ∈ T, g i = S.card := by
    unfold g
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr hm]
  have d : ∑ i ∈ T, g i ^ 2 = ∑ q ∈ S, g (f q) := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun i _ => ?_
    calc
      g i ^ 2 = ∑ _q ∈ S.filter (fun q => f q = i), g i := by
        rw [sum_const, smul_eq_mul, sq]
      _ = _ := sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
  have bound := sq_sum_le_card_mul_sum_sq (s := T) (f := g)
  rw [c,d,show T.card = p-2 by simp [T]] at bound
  simpa only [Nat.cast_id] using bound

