import OMAReductions.R_oeis_a349295_R3_H1_R1
import Mathlib

open Finset

private def cutoff (n : ℕ) (r z : ℤ) : ℕ :=
  min n (Nat.sqrt (z.toNat / r.toNat))

private theorem under (r z : ℤ) (hr : 0 < r) (d : ℕ) :
    r*((d:ℤ)+1)^2 ≤ z ↔ d < Nat.sqrt (z.toNat/r.toNat) := by
  have pos : 0 < r.toNat := by omega
  change _ ↔ d+1 ≤ _
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le pos,mul_comm ((d+1)^2)]
  by_cases hz : 0 ≤ z
  · rw [← Int.ofNat_le]
    push_cast
    rw [Int.toNat_of_nonneg hz,Int.toNat_of_nonneg hr.le]
  · have hp : 0 < r*((d:ℤ)+1)^2 := by positivity
    have hp' : 0 < r.toNat*(d+1)^2 := by positivity
    omega

private theorem sum_cut (n : ℕ) (r z : ℤ) (hr : 0 < r) :
    (∑ d : Fin n, if r*((d.val:ℤ)+1)^2 ≤ z then (1:ℕ) else 0) = cutoff n r z := by
  simp_rw [under r z hr]
  rw [← card_filter,← Fintype.card_subtype]
  let e : {d : Fin n // d.val < Nat.sqrt (z.toNat/r.toNat)} ≃ Fin (cutoff n r z) :=
    { toFun := fun d => ⟨d.val.val, lt_min d.val.isLt d.property⟩
      invFun := fun d => ⟨⟨d.val,(lt_min_iff.mp d.isLt).1⟩,(lt_min_iff.mp d.isLt).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_fin]

theorem OMA.solution : OMA.R_oeis_a349295_R3_H1_R1.H3 := by
  intro n r U V Z hr
  dsimp only
  let D := (Nat.sqrt (U*V-1).toNat : ℤ)
  by_cases good : 0 < U ∧ 0 < V
  · have pos : 0 < U*V := mul_pos good.1 good.2
    have range_test (t : ℤ) : t^2 < U*V ↔ -D ≤ t ∧ t ≤ D := by
      rw [← abs_le,← Int.natCast_natAbs]
      unfold D
      rw [Int.ofNat_le,Nat.le_sqrt',← Int.ofNat_le]
      push_cast
      rw [sq_abs,Int.toNat_of_nonneg (by omega)]
      omega
    rw [if_pos good]
    change _ = cutoff n r (Z+D) - cutoff n r (Z-D-1)
    rw [← sum_cut _ _ _ hr,← sum_cut _ _ _ hr]
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    simp only [range_test]
    have := good.1
    have : 0 ≤ D := Int.natCast_nonneg _
    split_ifs <;> omega
  · rw [if_neg good]
    apply sum_eq_zero
    intro d _
    apply if_neg
    rintro ⟨hu,h⟩
    have hv : V ≤ 0 := by omega
    have := mul_nonpos_of_nonneg_of_nonpos hu.le hv
    exact (sq_nonneg _).not_gt (h.trans_le this)
