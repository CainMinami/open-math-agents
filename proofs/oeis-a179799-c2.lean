import OMAStatements.S_oeis_a179799_c2
import Mathlib.Tactic

open OMA.S_oeis_a179799_c2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finiteBound :
    ∀ z x : Fin 25, z.val ∈ positions → z.val ≤ x.val →
      x.val ≠ 4 → x.val ≠ 9 → x.val ≠ 16 → gap z.val ≤ gap x.val := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a179799_c2.main := by
  have bound (x : Nat) (hx : 0 < x) :
      0 < gap x ∧ ∀ y, y^2 < x^13 → gap x ≤ x^13 - y^2 := by
    have hp : 0 < x^13 := pow_pos hx _
    have hs : (best x)^2 ≤ x^13 - 1 := by
      simpa [best, pow_two] using Nat.sqrt_le (x^13 - 1)
    refine ⟨by unfold gap; omega, ?_⟩
    intro y hy
    have hy' : y ≤ best x := by
      apply Nat.le_sqrt.mpr
      rw [← pow_two]
      omega
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left hy' 2) _
  refine ⟨bound, ?_⟩
  intro z hz x y hzx hx hn hy
  have hx' : 0 < x := by
    by_contra! h
    have he : x = 0 := by omega
    exact hn 0 (by simpa using he)
  have h4 : x ≠ 4 := hn 2
  have h9 : x ≠ 9 := hn 3
  have h16 : x ≠ 16 := hn 4
  exact (finiteBound ⟨z, by omega⟩ ⟨x, by omega⟩ hz hzx h4 h9 h16).trans
    ((bound x hx').2 y hy)
