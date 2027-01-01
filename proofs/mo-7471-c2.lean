import OMAStatements.S_mo_7471_c2

open OMA.S_mo_7471_c2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_7471_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q α x
    unfold R T
    ring
  · intro p q α y hp h
    unfold R
    rw [h, zero_mul, add_zero, ← sub_eq_zero (a := y^3)]
    have eq : 2/3*α^2*p^2 - α^3*q + q^2 + α*p*q + 2/27*p^3 =
        -(9*q^3*α/p^2 + 4/3*α*p*q - 8/27*p^3 - 2*q^2) := by
      calc
        _ = -(9*q^3*α/p^2 + 4/3*α*p*q - 8/27*p^3 - 2*q^2) +
            (2/3*p - α*q/p + 3*q^2/p^2)*(p*α^2 - p^2/3 + 3*α*q) := by field_simp; ring
        _ = _ := by rw [h, mul_zero, add_zero]
    constructor
    · intro hy
      linear_combination hy - eq
    · intro hy
      linear_combination hy + eq
  · intro a b c d e α β
    dsimp only
    have h : top₄ (T α β a) (T α β b) (T α β c) (T α β d) (T α β e) =
        α*top₄ a b c d e - 5*β + 2*top₃ a b c d e - (top₄ a b c d e)^2 := by
      unfold top₄ top₃ T
      ring
    rw [← h]
    apply and_congr_right
    intro hz
    have k : top₃ (T α β a) (T α β b) (T α β c) (T α β d) (T α β e) =
        α^2*top₃ a b c d e - 10*β^2 + α*(3*top₂ a b c d e - top₃ a b c d e*top₄ a b c d e) +
        2*top₁ a b c d e - 2*top₂ a b c d e*top₄ a b c d e + (top₃ a b c d e)^2 := by
      unfold top₄ top₃ top₂ top₁ T
      unfold top₄ T at hz
      linear_combination -4*β*hz
    rw [k]
