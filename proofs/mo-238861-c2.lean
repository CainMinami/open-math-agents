import OMAStatements.S_mo_238861_c2
import Mathlib

namespace W3hCD
open OMA.S_mo_238861_c2 Matrix

lemma cd (p : ℕ → ℝ → ℝ) (a b : ℕ → ℝ)
    (h0 : ∀ x, x * p 0 x = a 1 * p 1 x + b 0 * p 0 x)
    (h : ∀ j x, x * p (j + 1) x = a (j + 2) * p (j + 2) x + b (j + 1) * p (j + 1) x + a (j + 1) * p j x)
    (k : ℕ) (x y : ℝ) : (x - y) * ∑ j ∈ Finset.range (k + 1), p j x * p j y =
      a (k + 1) * (p (k + 1) x * p k y - p k x * p (k + 1) y) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    linear_combination p 0 y * h0 x - p 0 x * h0 y
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    linear_combination p (k + 1) y * h k x - p (k + 1) x * h k y

variable {N k : ℕ} (w : Fin N → ℝ) (f : Fin k → Fin N → ℝ)

/-- The weighted design matrix. -/
noncomputable def G : Matrix (Fin N) (Fin k) ℝ := Matrix.of fun m j => √(w m) * f j m

lemma K_eq : cdKernel w f = G w f * (G w f)ᵀ := by
  ext m n
  simp only [cdKernel, G, of_apply, mul_apply, transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma GtG (hw : ∀ m, 0 ≤ w m) (ho : ∀ i j, ∑ m, w m * f i m * f j m = if i = j then 1 else 0) :
    (G w f)ᵀ * G w f = 1 := by
  ext i j
  simp only [G, of_apply, mul_apply, transpose_apply, one_apply]
  rw [← ho i j]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := Real.mul_self_sqrt (hw m)
  linear_combination f i m * f j m * this

end W3hCD

open OMA.S_mo_238861_c2 Matrix W3hCD in
theorem OMA.solution : type_of% @OMA.S_mo_238861_c2.main := by
  refine ⟨cd, fun N k w f hw ho => ?_⟩
  have hG := GtG w f hw ho
  have hP : cdKernel w f * cdKernel w f = cdKernel w f := by
    rw [K_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (G w f)ᵀ, hG, Matrix.one_mul]
  refine ⟨by rw [K_eq, transpose_mul, transpose_transpose], hP, ?_, fun v c hv hc => ?_⟩
  · rw [K_eq, trace_mul_comm, hG, trace_one, Fintype.card_fin]
  · have h2 : cdKernel w f *ᵥ (cdKernel w f *ᵥ v) = (c * c) • v := by
      rw [hc, mulVec_smul, hc, smul_smul]
    rw [mulVec_mulVec, hP, hc] at h2
    have h3 : (c * c - c) • v = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have : c * (c - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · exact absurd h hv
