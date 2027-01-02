import OMAStatements.S_arxiv_2611_14105_c2
import Mathlib

namespace Lane3KA.Arxiv261114105

open Polynomial OMA.S_arxiv_2611_14105_c2

lemma rel_root (k r : ℕ) : x k r ^ (r + 1) + uS k r * x k r ^ r = 0 := by
  have key : ∀ y : S k r, (X ^ (r + 1) + C (u k) * X ^ r : (B k)[X]).eval₂
      (AdjoinRoot.of (rel k r)) y = y ^ (r + 1) + uS k r * y ^ r := by
    intro y
    simp [uS]
  have h := AdjoinRoot.eval₂_root (rel k r)
  rw [← key]
  exact h

lemma u_pow_succ (k : ℕ) : u k ^ (k + 1) = 0 := by
  have h := AdjoinRoot.eval₂_root ((X : ℚ[X]) ^ (k + 1))
  simpa [eval₂_X_pow, u] using h

lemma u_pow_ne (k : ℕ) : u k ^ k ≠ 0 := by
  intro h
  have h1 : AdjoinRoot.mk ((X : ℚ[X]) ^ (k + 1)) (X ^ k) = 0 := by
    rw [map_pow, AdjoinRoot.mk_X]
    exact h
  rw [AdjoinRoot.mk_eq_zero] at h1
  have h2 := Polynomial.natDegree_le_of_dvd h1 (pow_ne_zero k X_ne_zero)
  simp at h2

lemma rel_natDegree (k r : ℕ) : (rel k r).natDegree = r + 1 := by
  have : Nontrivial (B k) := ⟨⟨u k ^ k, 0, u_pow_ne k⟩⟩
  unfold rel
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · calc (C (u k) * X ^ r).natDegree ≤ r := natDegree_C_mul_X_pow_le (u k) r
      _ < (X ^ (r + 1) : (B k)[X]).natDegree := by simp

lemma rel_monic (k r : ℕ) : (rel k r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, rel_natDegree]
  simp [rel, coeff_X_pow]

lemma pow_formula (k r : ℕ) : ∀ j : ℕ, x k r ^ (r + j) = (-uS k r) ^ j * x k r ^ r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h := rel_root k r
    have h1 : x k r ^ (r + 1) = -uS k r * x k r ^ r := by linear_combination h
    calc x k r ^ (r + (j + 1)) = x k r * x k r ^ (r + j) := by ring
      _ = x k r * ((-uS k r) ^ j * x k r ^ r) := by rw [ih]
      _ = (-uS k r) ^ j * x k r ^ (r + 1) := by ring
      _ = (-uS k r) ^ (j + 1) * x k r ^ r := by rw [h1]; ring

lemma top_ne (k r : ℕ) : x k r ^ (k + r) ≠ 0 := by
  intro h
  rw [show k + r = r + k from add_comm k r, pow_formula k r k, neg_pow] at h
  have hu : ((-1 : S k r) ^ k) * ((-1) ^ k) = 1 := by
    rw [← mul_pow]
    simp
  have h2 : uS k r ^ k * x k r ^ r = 0 := by
    calc uS k r ^ k * x k r ^ r = ((-1 : S k r) ^ k * (-1) ^ k) * (uS k r ^ k * x k r ^ r) := by
          rw [hu, one_mul]
      _ = (-1 : S k r) ^ k * ((-1) ^ k * uS k r ^ k * x k r ^ r) := by ring
      _ = 0 := by rw [h, mul_zero]
  have h3 : AdjoinRoot.mk (rel k r) (C (u k ^ k) * X ^ r) = 0 := by
    rw [map_mul, AdjoinRoot.mk_C, map_pow, map_pow, AdjoinRoot.mk_X]
    exact h2
  rw [AdjoinRoot.mk_eq_zero] at h3
  have hne : C (u k ^ k) * X ^ r ≠ 0 := by
    intro h0
    have h6 := congrArg (fun g => Polynomial.coeff g r) h0
    simp only [coeff_C_mul_X_pow, coeff_zero] at h6
    exact u_pow_ne k h6
  obtain ⟨g, hg⟩ := h3
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hne hg
  have h4 := (rel_monic k r).natDegree_mul' hg0
  rw [← hg, rel_natDegree] at h4
  have h5 : (C (u k ^ k) * X ^ r).natDegree ≤ r := natDegree_C_mul_X_pow_le _ r
  omega

lemma top_succ (k r : ℕ) : x k r ^ (k + r + 1) = 0 := by
  rw [show k + r + 1 = r + (k + 1) by omega, pow_formula k r (k + 1), neg_pow]
  have : uS k r ^ (k + 1) = 0 := by
    unfold uS
    rw [← map_pow, u_pow_succ, map_zero]
  rw [this]
  ring

end Lane3KA.Arxiv261114105

open Lane3KA.Arxiv261114105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14105_c2.main := by
  intro k r
  refine ⟨pow_formula k r, top_ne k r, top_succ k r, ?_, ?_⟩
  · rw [Ideal.span_singleton_pow, Ne, Ideal.span_singleton_eq_bot]
    exact top_ne k r
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    exact top_succ k r
