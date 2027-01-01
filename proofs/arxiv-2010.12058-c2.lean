import OMAStatements.S_arxiv_2010_12058_c2
import Mathlib

/-!
Proof for `arxiv-2010.12058-c2`: the block Pythagorean identity `WᵀW = XᵀX - SᵀS`, then with
`w = R⁻¹ v` one has `|Qv|² = |v|² + wᵀEw` and `|v|² ≥ (σ² - δ)|w|²`.
-/

namespace Arxiv201012058C2

open Matrix

lemma gramv {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (w : Fin k → ℝ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ((Aᵀ * A) *ᵥ w) := by
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma pyth {n p s : ℕ} (P : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (hP : Pᵀ * P = 1) :
    (X - P * (Pᵀ * X))ᵀ * (X - P * (Pᵀ * X)) = Xᵀ * X - (Pᵀ * X)ᵀ * (Pᵀ * X) := by
  have h1 : (P * (Pᵀ * X))ᵀ * (P * (Pᵀ * X)) = (Pᵀ * X)ᵀ * (Pᵀ * X) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP, Matrix.one_mul]
  have h2 : Xᵀ * (P * (Pᵀ * X)) = (Pᵀ * X)ᵀ * (Pᵀ * X) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h3 : (P * (Pᵀ * X))ᵀ * X = (Pᵀ * X)ᵀ * (Pᵀ * X) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3]
  abel

end Arxiv201012058C2

open Arxiv201012058C2 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_12058_c2.main := by
  intro n p s P X R E δ σ2 hP hR hchol hδ hσ hE hW Q
  set W := X - P * (Pᵀ * X) with hWdef
  have hWW : Wᵀ * W = Rᵀ * R + E := by
    rw [hWdef, pyth P X hP, hchol]; abel
  refine ⟨?_, fun v => ?_⟩
  · have : Pᵀ * W = 0 := by
      rw [hWdef, Matrix.mul_sub, ← Matrix.mul_assoc, hP, Matrix.one_mul, sub_self]
    change Pᵀ * (W * R⁻¹) = 0
    rw [← Matrix.mul_assoc, this, Matrix.zero_mul]
  · set w := R⁻¹ *ᵥ v with hw
    have hRw : R *ᵥ w = v := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
    have hQv : Q *ᵥ v = W *ᵥ w := by
      change (W * R⁻¹) *ᵥ v = W *ᵥ w
      rw [← Matrix.mulVec_mulVec]
    have hkey : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v + w ⬝ᵥ (E *ᵥ w) := by
      rw [hQv, gramv, hWW, Matrix.add_mulVec, dotProduct_add, ← gramv, hRw]
    have ha : 0 ≤ w ⬝ᵥ w := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 := hE w
    have h2 := hW w
    rw [← hQv, hkey] at h2
    have hlow : (σ2 - δ) * (w ⬝ᵥ w) ≤ v ⬝ᵥ v := by
      have := (abs_le.1 h1).2
      nlinarith
    rw [hkey, add_sub_cancel_left]
    have hpos : 0 < σ2 - δ := by linarith
    calc |w ⬝ᵥ (E *ᵥ w)| ≤ δ * (w ⬝ᵥ w) := h1
      _ ≤ δ / (σ2 - δ) * (v ⬝ᵥ v) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left hlow hδ]
