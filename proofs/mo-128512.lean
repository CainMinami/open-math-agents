import OMAStatements.S_mo_128512
import Mathlib

/-! New: only the Clifford relations, the adjoints and `γ⁵ = diag (-1, -1, 1, 1)` are checked on entries; all other matrix identities follow from
`(γ μ)ᴴ * γ 0 = γ 0 * γ μ`. The real bilinears are `IsHermitian.im_star_dotProduct_mulVec_self`. The Yang-Mills current is
`I * tr (T Ψ (γ⁰ γ^μ)ᵀ Ψᴴ)` with `Ψ` the matrix of spinors, so reality and gauge invariance are cyclicity of the trace. -/

open OMA.S_mo_128512 Matrix
open OMA.S_mo_128512 renaming gamma → γ, gamma5 → Γ, spinGen → σ

theorem C : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (if μ = ν then 2 * eta μ else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro μ ν
  ext i j
  simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;> simp [γ, eta] <;> norm_num

theorem O : γ 0 * γ 0 = 1 := by simpa [← two_smul ℂ, eta] using C 0 0

theorem E μ : (γ μ)ᴴ = eta μ • γ μ := by
  ext i j
  simp only [conjTranspose_apply, Matrix.smul_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [γ, eta]

theorem K μ : (γ μ)ᴴ * γ 0 = γ 0 * γ μ := by
  rw [E]
  have := C 0 μ
  fin_cases μ <;> simp_all [eta, add_eq_zero_iff_eq_neg]

theorem G : Γ = diagonal ![-1, -1, 1, 1] := by
  ext i j
  simp [Γ, mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [γ] <;> ring_nf <;> simp

theorem A μ : Γ * γ μ = -(γ μ * Γ) := by
  ext i j
  simp [G]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [γ]

theorem X : (γ 0)ᴴ = γ 0 := by simp [E, eta]

theorem B μ ν : (γ 0 * σ μ ν)ᴴ = -(γ 0 * σ μ ν) := by
  simp [σ, mul_sub, mul_assoc, X, K]
  simp [← mul_assoc, K]
  module

theorem T {n} [Fintype n] {M : Matrix n n ℂ} (h : Mᴴ = M) ψ : (star ψ ⬝ᵥ M *ᵥ ψ).im = 0 := IsHermitian.im_star_dotProduct_mulVec_self h ψ

theorem Y {m} μ T (ψ : Fin m → _) : ymCurrent μ T ψ = Complex.I * (T * of ψ * (γ 0 * γ μ)ᵀ * (of ψ)ᴴ).trace := by
  unfold ymCurrent
  generalize γ 0 * γ μ = N
  congr 1
  simp [trace, mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  congr! 2
  ring

theorem OMA.solution : type_of% @OMA.S_mo_128512.main := by
  have z : Γ * Γ = 1 := by
    simp [G, ← diagonal_one, funext_iff, Fin.forall_fin_succ]
  have g : Γᴴ = Γ := by
    simp [G, Fin.forall_fin_succ]
  refine ⟨C, ⟨X, ?_, fun μ ↦ ?_⟩, ⟨G, z, g, A, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun μ ν ↦ ⟨B μ ν, ?_, fun ψ φ ↦ ?_⟩, fun ψ ↦ ⟨?_, ?_, fun μ ↦ ?_, fun μ ↦ ?_, ?_⟩, fun m μ T U ψ h i ↦ ⟨?_, ?_⟩⟩
  · intro k h
    fin_cases k <;> simp_all [E, eta]
  · rw [mul_assoc, K, ← mul_assoc, O, one_mul]
  · simp [G, trace, Fin.sum_univ_four]
  · simp [projP, projM, ← smul_add, ← two_smul ℂ]
  any_goals
    simp [projP, projM, mul_add, add_mul, mul_sub, sub_mul, z]
    try module
  iterate 2 simp [projP, projM, g]
  · simp [projP, G, trace, Fin.sum_univ_four, one_apply]
    norm_num
  · simp [projM, G, trace, Fin.sum_univ_four, one_apply]
    norm_num
  · simp [σ, sub_mul, mul_sub, ← mul_assoc, A]
    simp [mul_assoc, A]
    module
  · have : (σ μ ν)ᴴ * γ 0 = -(γ 0 * σ μ ν) := by simpa [X] using B μ ν
    simp [diracPair, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, this, neg_mulVec]
  · exact T X ψ
  · have := T (M := Complex.I • (γ 0 * Γ)) (by simp [X, g, A]) ψ
    simpa [smul_mulVec] using this
  · exact T (by simp [X, K]) ψ
  · exact T (by simp [X, K, g, mul_assoc, ← mul_assoc Γ, A]) ψ
  · simp [O, dotProduct, Complex.normSq_apply]
  · rw [Y]
    have w : (γ 0 * γ μ)ᵀᴴ = (γ 0 * γ μ)ᵀ := congrArg transpose (show (γ 0 * γ μ)ᴴ = _ by simp [X, K])
    have := trace_conjTranspose (T * of ψ * (γ 0 * γ μ)ᵀ * (of ψ)ᴴ)
    simp only [conjTranspose_mul, h, w, conjTranspose_conjTranspose, ← Matrix.mul_assoc] at this
    rw [trace_mul_comm] at this
    simp only [neg_mul, trace_neg, ← Matrix.mul_assoc] at this
    simp [Complex.ext_iff] at *
    grind
  · rw [Y, Y, show of (gaugeAct U ψ) = U * of ψ by ext; simp [gaugeAct, mul_apply]]
    simp only [conjTranspose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc, i, one_mul]
    simp only [Matrix.mul_assoc T, i, mul_one]
