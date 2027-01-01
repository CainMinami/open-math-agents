import OMAStatements.S_mo_286943_c2
import Mathlib

namespace CnotGen286943

open Matrix OMA.S_mo_286943_c2

theorem zmod2_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem det_cnot {n : ℕ} (i j : Fin n) (h : i ≠ j) : (cnot i j).det = 1 :=
  det_transvection_of_ne j i (Ne.symm h) 1

theorem det_prod {n : ℕ} (l : List (Fin n × Fin n)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    (l.map fun p => cnot p.1 p.2).prod.det = 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, det_mul, det_cnot _ _ (hl p (by simp)),
      ih (fun q hq => hl q (by simp [hq])), one_mul]

theorem gen {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Fin n × Fin n), (∀ p ∈ l, p.1 ≠ p.2) ∧
      M = (l.map fun p => cnot p.1 p.2).prod := by
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∃ l : List (Fin n × Fin n), (∀ p ∈ l, p.1 ≠ p.2) ∧
      N = (l.map fun p => cnot p.1 p.2).prod) M hM
  · intro D hD
    refine ⟨[], by simp, ?_⟩
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    have : D = fun _ => 1 := funext fun i => zmod2_ne_zero _ (hD i (Finset.mem_univ _))
    simp [this]
  · intro t
    by_cases hc : t.c = 0
    · refine ⟨[], by simp, ?_⟩
      rw [TransvectionStruct.toMatrix, hc, transvection_zero]; simp
    · refine ⟨[(t.j, t.i)], by simpa using Ne.symm t.hij, ?_⟩
      rw [TransvectionStruct.toMatrix, zmod2_ne_zero _ hc]
      simp [cnot, transvection]
  · rintro A B - - ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun p hp => ?_, by simp⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h₁ p hp
    · exact h₂ p hp

end CnotGen286943

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286943_c2.main := by
  intro n
  refine ⟨fun i j x hij => ?_, fun M => ⟨CnotGen286943.gen M, ?_⟩⟩
  · rw [OMA.S_mo_286943_c2.cnot, add_mulVec, one_mulVec, single_mulVec]
    funext k
    by_cases hk : k = j
    · subst hk; simp [add_comm]
    · simp [Function.update_of_ne hk]
  · rintro ⟨l, hl, rfl⟩
    rw [CnotGen286943.det_prod l hl]; exact one_ne_zero
