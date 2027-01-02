import OMAStatements.S_mo_512412

/-!
Disproof for mo-512412. Take the four skew-symmetric `6 × 6` matrices
`F₀ = e₀₁ + e₄₅`, `F₁ = e₀₁ + e₁₂`, `F₂ = e₀₃ + e₁₅ + e₂₄`, `F₃ = e₀₅ + e₁₃`
(`eₐᵦ = Eₐᵦ - Eᵦₐ`). Solving the linear equations `Aᵀ Fᵢ + Fᵢ A = Σⱼ Bᵢⱼ Fⱼ` shows that only
scalar `A`, `B` satisfy them, while `A = diag(1,1,1,-1,-1,-1)`, `B = diag(1,1,-1,-1)` is a
non-scalar solution of `Aᵀ Fᵢ A = Σⱼ Bᵢⱼ Fⱼ`.
-/

open Matrix OMA.S_mo_512412

open _root_.Fin renaming forall_fin_succ → fa, prod_univ_succ → prS

namespace Orbit

def e (i j : Fin 6) : Mat 6 := of λ a b ↦
  if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0

def F : Fin 4 → Mat 6 := ![
  e 0 1 + e 4 5,
  e 0 1 + e 1 2,
  e 0 3 + e 1 5 + e 2 4,
  e 0 5 + e 1 3]

set_option maxHeartbeats 4500000 in
lemma lie (A : Mat 6) (B : Mat 4)
    (h : ∀ i, A.transpose * F i + F i * A = mix B F i) :
    ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4) := by
  simp [← ext_iff, fa, F, e, mix, Matrix.mul_apply, Fin.sum_univ_succ] at h
  refine ⟨A 0 0, B 0 0, ?_⟩
  simp [← ext_iff, fa, one_apply]
  grind only

end Orbit

open Orbit in
theorem OMA.solution : type_of% @OMA.S_mo_512412.main := by
  intro H
  have hF0 : F ≠ 0 := by
    intro h
    have := congrArg (· 0 0 1) h
    simp [F, e] at this
  have hskew : ∀ i, (F i).transpose = -(F i) := by
    simp [← ext_iff, fa, F, e]
  let U : Mat 6 := diagonal ![1,1,1,-1,-1,-1]
  let V : Mat 4 := diagonal ![1,1,-1,-1]
  have hg : ∀ i, U.transpose * F i * U = mix V F i := by
    intro i
    ext r c
    simp only [mix, U, V, diagonal_transpose, mul_diagonal, diagonal_mul,
      Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four, diagonal_apply]
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [F, e]
  obtain ⟨a, b, hA, -⟩ := H F hF0 hskew lie U V (by simp [U, det_diagonal, prS])
    (by simp [V, det_diagonal, prS]) hg
  have h1 := congrArg (· 0 0) hA
  have h2 := congrArg (· 3 3) hA
  simp [U] at h1 h2
  rw [← h1] at h2
  norm_num at h2
