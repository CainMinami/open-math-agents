import OMAStatements.S_mo_295120_c2
import Mathlib

open Matrix OMA.S_mo_295120_c2

namespace W3aMo295120

theorem vec_id (v : Fin 3 → ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    D *ᵥ v = Dᵀ *ᵥ v - v ⨯₃ curl D := by
  ext i
  fin_cases i <;>
    simp [curl, crossProduct, mulVec, dotProduct, Fin.sum_univ_three, transpose_apply] <;> ring

end W3aMo295120

theorem OMA.solution : type_of% @OMA.S_mo_295120_c2.main := by
  intro v vt dp D ρ g hρ
  have hid := W3aMo295120.vec_id v D
  have hid' : ∀ i, (v ⨯₃ curl D) i = (Dᵀ *ᵥ v) i - (D *ᵥ v) i := by
    intro i
    rw [hid]
    simp
  refine ⟨hid, ?_, ?_⟩
  · constructor
    · intro h
      funext i
      rw [h]
      dsimp only
      rw [hid' i]
      ring
    · intro h
      funext i
      have hi := congrFun h i
      rw [hid' i]
      linarith
  · intro h
    constructor
    · intro h2
      by_cases h1 : ρ = 1
      · exact Or.inl h1
      · right
        funext i
        have a := congrFun h i
        have b := congrFun h2 i
        have e : (v ⨯₃ curl D) i / ρ = (v ⨯₃ curl D) i := by linarith
        have c : (v ⨯₃ curl D) i * (1 - 1 / ρ) = 0 := by
          rw [mul_sub, mul_one, mul_one_div, e, sub_self]
        rcases mul_eq_zero.mp c with c | c
        · simpa using c
        · exfalso
          apply h1
          rw [sub_eq_zero, eq_comm, one_div, inv_eq_one] at c
          exact c
    · rintro (h1 | h1)
      · subst h1
        simpa using h
      · rw [h]
        funext i
        rw [h1]
        simp
