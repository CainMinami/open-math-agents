import OMAReductions.R_oeis_a366278_R1_H1_R1_H1_R1
import Mathlib

open Finset

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a366278_R1_H1_R1_H1_R1.H1 := by
  intro k x hk hl hu S hz sep eq
  have pack (D : Finset ℕ)
      (gap : ∀ i ∈ D, ∀ j ∈ D, i < j → i+4 ≤ j) :
      ∀ L : ℕ, (∀ i ∈ D, i+4 ≤ L) → 15*(∑ i ∈ D, 2^i) < 2^L := by
    induction D using Finset.induction_on_max with
    | empty => intro L _; simp
    | @insert b D high ih =>
      intro L lim
      have prev := ih (fun i hi j hj => gap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
        b (fun i hi => gap i (mem_insert_of_mem hi) b (mem_insert_self _ _) (high i hi))
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (lim b (mem_insert_self _ _))
      rw [sum_insert (fun h => (high b h).false)]
      rw [pow_add] at le
      linarith
  let a := S.max' ⟨0,hz⟩
  have ha : a ∈ S := S.max'_mem _
  have hi (i : ℕ) (h : i ∈ S) : i ≤ a := S.le_max' i h
  refine ⟨a,ha,?_,hi⟩
  have lb : 2^a ≤ ∑ i ∈ S, 2^i :=
    single_le_sum (f := fun i => 2^i) (fun _ _ => Nat.zero_le _) ha
  have ub := pack S sep (a+4) (fun i h => Nat.add_le_add_right (hi i h) 4)
  rw [pow_add] at ub
  have pl := Nat.pow_lt_pow_left hl (by decide : 4 ≠ 0)
  have pu := Nat.pow_lt_pow_left hu (by decide : 4 ≠ 0)
  have e : (2^k)^4 = 2^(4*k) := by rw [← pow_mul, mul_comm k 4]
  rw [mul_pow,mul_pow,e] at pl pu
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+6 ≤ 4*k by omega)
    rw [pow_add] at p
    linarith
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*k ≤ a+4 by omega)
    rw [pow_add] at p
    linarith
