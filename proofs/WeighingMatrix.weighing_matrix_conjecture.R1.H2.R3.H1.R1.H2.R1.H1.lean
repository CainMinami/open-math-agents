import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1

/-
WeighingMatrix.weighing_matrix_conjecture.R1.H2.R3.H1.R1.H2.R1.H1 — 4 point GLUE step assembly, line 1 cycle 68.
Assembly pin 7706d86ffa7dd95fb782e516c6565aa88359e914.
Sources are the step reduction and its 2 child proofs, fetched binary at that pin.
reduction md5 ecbfd74275befdf82f2aa5704f534495.
H1 md5 ae6275fd6ef5a9c72388ca942e86ad3b.
H2 md5 006982ab1c1f261272096bcd1f802a31.
The reduction body is top-level and verbatim after its import line is removed.
Each child is inside its own namespace and section; only its reserved final is renamed.
Shared helper declarations handled by the wrappers: none; the reserved final is renamed. Every source option value is preserved.
The final glue applies the reduction main theorem to the 2 renamed child finals.
-/

/-! #### 1. Step reduction, verbatim body -/

/-!
Bisect H1 band (1, 11] at q = 6.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1

open Matrix WeighingMatrix Finset

def H1 : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 6 → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

def H2 : Prop :=
  ∀ q : ℕ, 6 < q → q ≤ 11 → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 6
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1

/-! #### Child H1, scoped body with final renamed to m_WeighingMatrix_weighing_matrix_conjecture_H1 -/

namespace OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H1
section

theorem m_WeighingMatrix_weighing_matrix_conjecture_H1 : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro q _ _ hodd h4 _
  exfalso
  interval_cases q
  · exact absurd hodd (by decide : ¬ Odd 2)
  · exact h4 ((by decide : Nat.Prime 11).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 4)
  · exact h4 ((by decide : Nat.Prime 19).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 6)

end
end OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H1

/-! #### Child H2, scoped body with final renamed to m_WeighingMatrix_weighing_matrix_conjecture_H2 -/

namespace OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H2
section

theorem m_WeighingMatrix_weighing_matrix_conjecture_H2 : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1.H2 := by
  intro q _ _ hodd h4 h8
  exfalso
  interval_cases q
  · exact h4 ((isPrimePow_nat_iff 27).2 ⟨3, 3, by decide, by decide, by decide⟩)
  · exact absurd hodd (by decide : ¬ Odd 8)
  · exact h8 ((by decide : Nat.Prime 71).isPrimePow)
  · exact absurd hodd (by decide : ¬ Odd 10)
  · exact h4 ((by decide : Nat.Prime 43).isPrimePow)

end
end OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H2

/-! #### Glue -/

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1.H1 :=
  OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1.main OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H1.m_WeighingMatrix_weighing_matrix_conjecture_H1 OMAMerge_WeighingMatrix_weighing_matrix_conjecture.H2.m_WeighingMatrix_weighing_matrix_conjecture_H2
