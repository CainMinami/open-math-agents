import OMAStatements.S_mo_196613_c2
import Mathlib

namespace P196613
open Complex OMA.S_mo_196613_c2

lemma xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma xi_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  have h2 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [completedRiemannZeta_eq]; unfold xi; field_simp; ring

lemma gam_ne {s : ℂ} (h0 : s ≠ 0) (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : Gammaℝ s ≠ 0 := by
  intro h
  rw [Gammaℝ_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rcases n with _ | n
  · exact h0 (by simpa using hn)
  · exact ht ⟨n, by rw [hn]; push_cast; ring⟩

lemma xi_formula {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (ht : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    xi s = 1 / 2 * s * (s - 1) * Gammaℝ s * riemannZeta s := by
  rw [xi_eq h0 h1, riemannZeta_def_of_ne_zero h0]
  have := gam_ne h0 ht
  field_simp

lemma xi_ne_of_one_lt {s : ℂ} (h : 1 < s.re) : xi s ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at h
  have h1 : s ≠ 1 := by rintro rfl; norm_num at h
  have hz := riemannZeta_ne_zero_of_one_le_re h.le
  rw [xi_eq h0 h1]
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have : completedRiemannZeta s ≠ 0 := fun h => hz (by rw [h, zero_div])
  have h2 := sub_ne_zero.mpr h1
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) this) two_ne_zero

lemma xi_triv {s : ℂ} (h : ∃ n : ℕ, s = -2 * (n + 1)) : xi s ≠ 0 := by
  obtain ⟨n, rfl⟩ := h
  rw [← xi_symm]
  apply xi_ne_of_one_lt
  have : (1 - -2 * ((n : ℂ) + 1)) = ((1 + 2 * (n + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this, ofReal_re]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- zeros of `xi` are the nontrivial zeros of zeta -/
lemma xi_zero (s : ℂ) :
    xi s = 0 ↔ riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  constructor
  · intro h
    have ht : ¬ ∃ n : ℕ, s = -2 * (n + 1) := fun ht => xi_triv ht h
    have h0 : s ≠ 0 := by rintro rfl; norm_num [xi] at h
    have h1 : s ≠ 1 := by rintro rfl; norm_num [xi] at h
    refine ⟨?_, ht, h1⟩
    rw [xi_formula h0 h1 ht] at h
    have h2 := sub_ne_zero.mpr h1
    have h3 := gam_ne h0 ht
    simpa [h0, h2, h3] using h
  · rintro ⟨hz, ht, h1⟩
    have h0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hz
    rw [xi_formula h0 h1 ht, hz, mul_zero]

lemma rh_iff : (∀ s : ℂ, xi s = 0 → s.re = 1 / 2) ↔ RiemannHypothesis := by
  constructor
  · intro h s hz ht h1
    exact h s ((xi_zero s).2 ⟨hz, ht, h1⟩)
  · intro h s hs
    obtain ⟨hz, ht, h1⟩ := (xi_zero s).1 hs
    exact h s hz ht h1

lemma dbl (z : ℂ) : z + z = 0 ↔ z = 0 := by
  rw [← two_mul]; simp

lemma plus_one : ConjPlus 1 ↔ RiemannHypothesis := by
  rw [← rh_iff]
  unfold ConjPlus
  simp only [ofReal_one, one_mul, xi_symm, dbl]

lemma half_symm (s : ℂ) : xi (1 / 2 - s) = xi (1 / 2 + s) := by
  rw [← xi_symm]; congr 1; ring

end P196613

open P196613 OMA.S_mo_196613_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_196613_c2.main := by
  have hm : ∀ s : ℂ, xi ((1 : ℝ) * s) - xi ((1 : ℝ) * (1 - s)) = 0 := by
    intro s; simp only [Complex.ofReal_one, one_mul, xi_symm, sub_self]
  refine ⟨?_, hm, ?_, ?_, ?_, plus_one, ?_, ?_, ?_⟩
  · intro s h0 h1 ht
    rw [xi_formula h0 h1 ht, Complex.Gammaℝ_def]
  · intro h
    have := h 0 (hm 0)
    norm_num at this
  · intro s; simp only [zero_add, xi_symm, sub_self]
  · intro s; rw [half_symm, sub_self]
  · rw [← rh_iff]; simp only [zero_add, xi_symm, dbl]
  · rw [← rh_iff]
    simp only [half_symm, dbl]
    constructor
    · intro h s hs
      have := h (s - 1 / 2) (by rw [← hs]; congr 1; ring)
      simp at this
      norm_num
      linarith
    · intro h s hs
      have := h _ hs
      simp at this
      exact this
  · intro h; exact plus_one.1 (h 1 one_ne_zero)
