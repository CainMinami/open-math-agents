import OMAStatements.S_arxiv_2609_13346_c2
import Mathlib

open OMA.S_arxiv_2609_13346_c2
open scoped ComplexOrder Matrix

private theorem traceHermReal {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : star ((A * B).trace) = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
    Matrix.trace_mul_comm]

private theorem addHerm {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ) : (L + Lᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

private theorem traceLaw {d : ℕ} (L γ ξ : Matrix (Fin d) (Fin d) ℂ) (htr : γ.trace = 1) :
    (measurementDerivative L γ ξ).trace = -((L + Lᴴ) * γ).trace * ξ.trace := by
  simp only [measurementDerivative, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.add_mul, htr]
  rw [Matrix.trace_mul_comm ξ Lᴴ]
  ring

private theorem derivHerm {d : ℕ} (L γ ξ : Matrix (Fin d) (Fin d) ℂ)
    (hγ : γ.IsHermitian) (hξ : ξ.IsHermitian) : (measurementDerivative L γ ξ).IsHermitian := by
  have hc1 : star (((L + Lᴴ) * ξ).trace) = ((L + Lᴴ) * ξ).trace :=
    traceHermReal _ _ (addHerm L) hξ
  have hc2 : star (((L + Lᴴ) * γ).trace) = ((L + Lᴴ) * γ).trace :=
    traceHermReal _ _ (addHerm L) hγ
  unfold Matrix.IsHermitian measurementDerivative
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, hξ.eq, hγ.eq, hc1, hc2]
  rw [add_comm (ξ * Lᴴ) (L * ξ)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13346_c2.main := by
  intro d _hd L γ hγ htr
  refine ⟨fun ξ => traceLaw L γ ξ htr, fun ξ hξ hξ0 => ⟨derivHerm L γ ξ hγ.isHermitian hξ, ?_⟩,
    ?_, fun ξ η => ?_, fun c ξ => ?_⟩
  · rw [traceLaw L γ ξ htr, hξ0, mul_zero]
  · simp only [measurementAdjoint, one_mul, mul_one, htr, one_smul, neg_smul]
    abel
  · simp only [measurementDerivative, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      add_smul, smul_add]
    abel
  · simp only [measurementDerivative, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, smul_sub, smul_add, smul_smul, mul_comm]
