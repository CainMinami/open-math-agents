import OMAReductions.R_oeis_a161622_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a161622_R2_H1_R1.H1 := by
  intro f mono L m h N hN
  let F := fun i => f (L+i)
  let Z := (range m).filter fun i => F (h+i) = F i
  let T := (range N).filter fun j => f (j+h) = f j
  have small : Z.card ≤ T.card := by
    apply card_le_card_of_injOn (fun i => L+i)
    · intro i hi
      obtain ⟨ri, eq⟩ := mem_filter.mp hi
      have := mem_range.mp ri
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (show L+i < N by omega), ?_⟩
      change f (L+i+h) = f (L+i)
      rw [show L+i+h = L+(h+i) by omega]
      exact eq
    · intro i _ j _ eq
      exact Nat.add_left_cancel eq
  have slide : m + ∑ i ∈ range m, F i ≤ Z.card + ∑ i ∈ range m, F (h+i) := by
    have each (i : ℕ) :
        1 + F i ≤ (if F (h+i) = F i then 1 else 0) + F (h+i) := by
      have up : F i ≤ F (h+i) := mono (by omega : L+i ≤ L+(h+i))
      split <;> omega
    have s := sum_le_sum (s := range m) (fun i _ => each i)
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_range,
      sum_boole, Nat.cast_id, Z] using s
  have shift : (∑ i ∈ range h, F i) + (∑ i ∈ range m, F (h+i)) =
      (∑ i ∈ range m, F i) + ∑ i ∈ range h, F (m+i) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm h m]
  have front : h*f L ≤ ∑ i ∈ range h, F i := by
    calc
      _ = ∑ _i ∈ range h, f L := by simp
      _ ≤ _ := sum_le_sum (fun i _ => mono (by omega : L ≤ L+i))
  have back : ∑ i ∈ range h, F (m+i) ≤ h*f (L+m+h) := by
    calc
      _ ≤ ∑ _i ∈ range h, f (L+m+h) := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        exact mono (by omega : L+(m+i) ≤ L+m+h)
      _ = _ := by simp
  change m ≤ T.card + h * (f (L+m+h) - f L)
  rw [Nat.mul_sub]
  omega
