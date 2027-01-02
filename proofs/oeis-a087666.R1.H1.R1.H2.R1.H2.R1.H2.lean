import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Track the successive residues of a natural number through a filtered digit tree. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro ok n hn h V j
  induction j with
  | zero =>
    change n % 243 ∈ [61]
    simp [hn]
  | succ j ih =>
    let m := 3^(j+5)
    have hm : 0 < m := by unfold m; positivity
    have he : n % 3^(j+1+5) = n % m + m * (n / m % 3) := by
      have hp : 3^(j+1+5) = m*3 := by
        rw [show j+1+5 = j+5+1 by omega, pow_succ]
      rw [hp]
      have hlo := Nat.mod_lt n hm
      have hhi := Nat.mod_lt (n/m) (show 0 < 3 by decide)
      have hlt : n%m + m*(n/m%3) < m*3 := by
        have := Nat.mul_le_mul_left m (show n/m%3 ≤ 2 by omega)
        omega
      have heq : n = n%m + m*(n/m%3) + m*3*(n/m/3) := by
        rw [Nat.add_assoc, mul_assoc m 3, ← mul_add, Nat.mod_add_div, Nat.mod_add_div]
      conv_lhs => rw [heq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [he]
    change _ ∈ (V j).flatMap (fun a =>
      ((List.range 3).filter (ok (j+5) a)).map fun t => a + 3^(j+5)*t)
    refine List.mem_flatMap.mpr ⟨_,ih,List.mem_map.mpr ⟨n / m % 3,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), h _ (by omega)⟩
