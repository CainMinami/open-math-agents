import OMAStatements.S_arxiv_2603_13105_c2
import Mathlib

namespace PfVol
open Polynomial OMA.S_arxiv_2603_13105_c2

lemma aeval_diag {n : ℕ} (d : Fin n → ℝ) (P : ℝ[X]) :
    aeval (Matrix.diagonal d) P = Matrix.diagonal (fun i => P.eval (d i)) := by
  have h := Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom (n := Fin n) ℝ (α := ℝ)) d P
  have h2 : (Matrix.diagonalAlgHom (n := Fin n) ℝ (α := ℝ)) d = Matrix.diagonal d := rfl
  rw [h2] at h
  rw [h]
  change Matrix.diagonal _ = _
  congr 1
  funext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : Fin n => ℝ) i) d P
  simp only [Pi.evalAlgHom_apply] at this
  rw [← this]; simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

lemma key {n : ℕ} {P Q : ℝ[X]} (h : PreservesVolume n P Q) (d : Fin n → ℝ) (hd : ∑ i, d i = 0)
    (hQ : ∏ i, Q.eval (d i) ≠ 0) : ∏ i, P.eval (d i) = ∏ i, Q.eval (d i) := by
  have hu : IsUnit (aeval (Matrix.diagonal d) Q) := by
    rw [Matrix.isUnit_iff_isUnit_det, aeval_diag, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 hQ
  have h1 := h (Matrix.diagonal d) (by rw [Matrix.trace_diagonal]; exact hd) hu
  rw [step, Matrix.det_mul, Matrix.det_nonsing_inv, aeval_diag, aeval_diag, Matrix.det_diagonal,
    Matrix.det_diagonal, Ring.inverse_eq_inv'] at h1
  field_simp at h1
  exact h1

lemma eq_of_ne {F G H : ℝ[X]} (hH : H ≠ 0) (h : ∀ x, H.eval x ≠ 0 → F.eval x = G.eval x) : F = G := by
  have : H * (F - G) = 0 := by
    apply Polynomial.funext
    intro x
    by_cases hx : H.eval x = 0
    · simp [hx]
    · simp [h x hx]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hH
  · exact sub_eq_zero.1 h

lemma pair {n : ℕ} (hn : 2 ≤ n) {P Q : ℝ[X]} (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : PreservesVolume n P Q) : P * P.comp (-X) = Q * Q.comp (-X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hne : Q * Q.comp (-X) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp [hQ] at this
  apply eq_of_ne hne
  intro x hx
  have := key h (Fin.cons x (Fin.cons (-x) (fun _ => 0))) (by simp [Fin.sum_univ_succ])
    (by simpa [Fin.prod_univ_succ, hQ] using hx)
  simpa [Fin.prod_univ_succ, hQ, hP] using this

lemma triple {n : ℕ} (hn : 3 ≤ n) {P Q : ℝ[X]} (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : PreservesVolume n P Q) (x : ℝ) (hx : Q.eval x ≠ 0) :
    C (P.eval x) * P * P.comp (-X - C x) = C (Q.eval x) * Q * Q.comp (-X - C x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : Q.comp (-X - C x) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (-x)) h0
    simp [hQ] at this
  have h2 : Q ≠ 0 := by rintro rfl; simp at hQ
  apply eq_of_ne (H := C (Q.eval x) * Q * Q.comp (-X - C x))
  · exact mul_ne_zero (mul_ne_zero (by simpa using hx) h2) h1
  intro y hy
  have := key h (Fin.cons x (Fin.cons y (Fin.cons (-y - x) (fun _ => 0))))
    (by simp [Fin.sum_univ_succ]; ring)
    (by simpa [Fin.prod_univ_succ, hQ, mul_assoc] using hy)
  simpa [Fin.prod_univ_succ, hQ, hP, mul_assoc] using this

lemma ode {n : ℕ} (hn : 3 ≤ n) {P Q : ℝ[X]} (hc : Consistent P Q) (h : PreservesVolume n P Q) :
    derivative P * Q - P * derivative Q = P * Q := by
  obtain ⟨hP, hQ, h1⟩ := hc
  have h2 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hp := pair (by omega) hP hQ h
  apply eq_of_ne h2
  intro x hx
  have ht := triple hn hP hQ h x hx
  have hp' : P.comp (-X - C x) * P.comp (X + C x) = Q.comp (-X - C x) * Q.comp (X + C x) := by
    have := congrArg (fun F => F.comp (X + C x)) hp
    have e : ((-X : ℝ[X]).comp (X + C x)) = -X - C x := by simp; ring
    simp only [mul_comp, comp_assoc, e] at this
    linear_combination this
  have hq0 : Q.comp (-X - C x) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (-x)) h0
    simp [hQ] at this
  have hk : C (P.eval x) * P * Q.comp (X + C x) = C (Q.eval x) * Q * P.comp (X + C x) := by
    apply mul_left_cancel₀ hq0
    linear_combination (-(C (P.eval x) * P)) * hp' + P.comp (X + C x) * ht
  have hd := congrArg (fun F => (derivative F).eval 0) hk
  simp [derivative_comp, hP, hQ] at hd
  simp only [eval_sub, eval_mul]
  linear_combination -hd + (P.eval x * Q.eval x) * h1

lemma nodeg {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : derivative P * Q - P * derivative Q = P * Q) : False := by
  have h1 : (derivative P * Q).degree < (P * Q).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.2 hQ) (degree_derivative_lt hP)
  have h2 : (P * derivative Q).degree < (P * Q).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.2 hP) (degree_derivative_lt hQ)
  have h3 := lt_of_le_of_lt (degree_sub_le (derivative P * Q) (P * derivative Q)) (max_lt h1 h2)
  rw [h] at h3
  exact lt_irrefl _ h3

end PfVol

open Polynomial OMA.S_arxiv_2603_13105_c2 PfVol in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn P Q hc h
    exact nodeg (by rintro rfl; simp [Consistent] at hc) (by rintro rfl; simp [Consistent] at hc)
      (ode hn hc h)
  · intro n hn P hc h
    have hp := pair hn hc.1 hc.2.1 h
    have hu : IsUnit P := IsUnit.of_mul_eq_one (P.comp (-X)) (by simpa using hp)
    obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.1 hu
    have := hc.2.2
    simp at this
  · refine ⟨by simp, by simp, ?_⟩
    simp; norm_num
  · intro A hA hu
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    rw [step, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have : (aeval A (1 + C (1 / 2 : ℝ) * X)).det = (aeval A (1 - C (1 / 2 : ℝ) * X)).det := by
      rw [Matrix.trace_fin_two] at hA
      simp [Matrix.det_fin_two, aeval_C, Algebra.algebraMap_eq_smul_one]
      linear_combination hA
    rw [this]
    exact mul_inv_cancel₀ hu.ne_zero
