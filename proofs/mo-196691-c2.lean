import OMAStatements.S_mo_196691_c2
import Mathlib

namespace W0_196691

open Polynomial Matrix

/-- If the upper right entry vanishes, every power has a vanishing upper right entry. -/
lemma pow_upper {A : Matrix (Fin 2) (Fin 2) ℤ} (h : A 0 1 = 0) :
    ∀ m : ℕ, (A ^ m) 0 1 = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, h]
    ring

/-- If the lower left entry vanishes, every power has a vanishing lower left entry. -/
lemma pow_lower {A : Matrix (Fin 2) (Fin 2) ℤ} (h : A 1 0 = 0) :
    ∀ m : ℕ, (A ^ m) 1 0 = 0 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, h]
    ring

/-- With zero diagonal, each power is diagonal or antidiagonal. -/
lemma pow_alternates {A : Matrix (Fin 2) (Fin 2) ℤ} (h00 : A 0 0 = 0) (h11 : A 1 1 = 0) :
    ∀ m : ℕ, (A ^ m) 0 0 = 0 ∨ (A ^ m) 0 1 = 0 := by
  intro m
  induction m with
  | zero => right; simp
  | succ m ih =>
    rcases ih with h | h
    · right
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h, h11]
      ring
    · left
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h, h00]
      ring

end W0_196691

theorem OMA.solution : type_of% @OMA.S_mo_196691_c2.main := by
  intro T D A
  constructor
  · rintro ⟨hnn, ⟨m, hm⟩, hchar⟩
    rw [Matrix.charpoly_fin_two] at hchar
    -- compare coefficients in degrees 1 and 0
    have h1 := congrArg (fun q : Polynomial ℤ => q.coeff 1) hchar
    have h0 := congrArg (fun q : Polynomial ℤ => q.coeff 0) hchar
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C] at h1 h0
    have htr : Matrix.trace A = T := by simpa using h1
    have hdet : A.det = D := by simpa using h0
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.det_fin_two] at hdet
    have hb : 1 ≤ A 0 1 := by
      rcases lt_or_ge 0 (A 0 1) with h | h
      · omega
      · exfalso
        have hz : A 0 1 = 0 := le_antisymm h (hnn 0 1)
        have := W0_196691.pow_upper hz m
        have := hm 0 1
        omega
    have hc : 1 ≤ A 1 0 := by
      rcases lt_or_ge 0 (A 1 0) with h | h
      · omega
      · exfalso
        have hz : A 1 0 = 0 := le_antisymm h (hnn 1 0)
        have := W0_196691.pow_lower hz m
        have := hm 1 0
        omega
    have hT : 1 ≤ T := by
      rcases lt_or_ge 0 (A 0 0 + A 1 1) with h | h
      · omega
      · exfalso
        have h00 : A 0 0 = 0 := by have := hnn 0 0; have := hnn 1 1; omega
        have h11 : A 1 1 = 0 := by have := hnn 0 0; have := hnn 1 1; omega
        rcases W0_196691.pow_alternates h00 h11 m with hz | hz
        · have := hm 0 0; omega
        · have := hm 0 1; omega
    exact ⟨hnn 0 0, hnn 1 1, hb, hc, hT, htr, by omega⟩
  · rintro ⟨ha, hd, hb, hc, hT, htr, hprod⟩
    refine ⟨?_, ⟨2, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simpa using by omega
    · have key : ∀ i j : Fin 2, (A ^ 2) i j = A i 0 * A 0 j + A i 1 * A 1 j := by
        intro i j
        rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      have hbc : 0 < A 0 1 * A 1 0 := mul_pos (by omega) (by omega)
      have hTpos : (0 : ℤ) < A 0 0 + A 1 1 := by omega
      have e00 : (A ^ 2) 0 0 = A 0 0 * A 0 0 + A 0 1 * A 1 0 := by rw [key]
      have e01 : (A ^ 2) 0 1 = (A 0 0 + A 1 1) * A 0 1 := by rw [key]; ring
      have e10 : (A ^ 2) 1 0 = (A 0 0 + A 1 1) * A 1 0 := by rw [key]; ring
      have e11 : (A ^ 2) 1 1 = A 1 0 * A 0 1 + A 1 1 * A 1 1 := by rw [key]
      intro i j
      fin_cases i <;> fin_cases j
      · show 0 < (A ^ 2) 0 0
        rw [e00]; nlinarith [mul_self_nonneg (A 0 0)]
      · show 0 < (A ^ 2) 0 1
        rw [e01]; exact mul_pos hTpos (by omega)
      · show 0 < (A ^ 2) 1 0
        rw [e10]; exact mul_pos hTpos (by omega)
      · show 0 < (A ^ 2) 1 1
        rw [e11]; nlinarith [mul_self_nonneg (A 1 1)]
    · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, htr]
      have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = D := by omega
      rw [this]
