import OMAStatements.S_mo_334247_c2
import Mathlib

namespace P334247

open MvPolynomial

lemma fin2_ext (s t : Fin 2 →₀ ℕ) (h0 : s 0 = t 0) (h1 : s 1 = t 1) : s = t := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma solve (s t : Fin 2 →₀ ℕ) (i j : Fin 2) (hij : i ≠ j)
    (h : s - Finsupp.single i 1 + (t - Finsupp.single j 1) = 0) (hs : s i ≠ 0) (ht : t j ≠ 0) :
    s = Finsupp.single i 1 ∧ t = Finsupp.single j 1 := by
  rw [add_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have e1 := fun m => DFunLike.congr_fun h1 m
  have e2 := fun m => DFunLike.congr_fun h2 m
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at e1 e2
  constructor
  · ext m
    have := e1 m
    by_cases hm : m = i
    · subst hm; simp at this ⊢; omega
    · simp [Finsupp.single_apply, Ne.symm hm] at this ⊢; omega
  · ext m
    have := e2 m
    by_cases hm : m = j
    · subst hm; simp at this ⊢; omega
    · simp [Finsupp.single_apply, Ne.symm hm] at this ⊢; omega

end P334247

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334247_c2.main := by
  intro k _ _ s t a b ha hb
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [pderiv_monomial, monomial_mul] at h
    have h0 := congrArg (coeff 0) h
    rw [coeff_sub, coeff_monomial, coeff_monomial, coeff_C] at h0
    simp only [if_true] at h0
    by_cases h1 : s - Finsupp.single 0 1 + (t - Finsupp.single 1 1) = 0
    · left
      rw [if_pos h1] at h0
      refine P334247.solve s t 0 1 (by decide) h1 ?_ ?_
      · intro hs; by_cases h2 : s - Finsupp.single 1 1 + (t - Finsupp.single 0 1) = 0
        · rw [if_pos h2, hs] at h0
          have hsz : s = Finsupp.single 1 1 := (P334247.solve s t 1 0 (by decide) h2 (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm) (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm)).1
          have := (P334247.solve s t 1 0 (by decide) h2 (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm) (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm)).2
          have e := DFunLike.congr_fun h1 1
          rw [hsz, this] at e
          simp at e
        · rw [if_neg h2, hs] at h0; simp at h0; exact hc h0.symm
      · intro ht; by_cases h2 : s - Finsupp.single 1 1 + (t - Finsupp.single 0 1) = 0
        · rw [if_pos h2, ht] at h0
          have hp := P334247.solve s t 1 0 (by decide) h2 (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm) (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm)
          have e := DFunLike.congr_fun h1 1
          rw [hp.1, hp.2] at e
          simp at e
        · rw [if_neg h2, ht] at h0; simp at h0; exact hc h0.symm
    · right
      rw [if_neg h1] at h0
      by_cases h2 : s - Finsupp.single 1 1 + (t - Finsupp.single 0 1) = 0
      · rw [if_pos h2] at h0
        exact P334247.solve s t 1 0 (by decide) h2 (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm) (by
            intro h3; rw [h3] at h0; simp at h0; exact hc h0.symm)
      · rw [if_neg h2] at h0; simp at h0; exact (hc h0.symm).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      simp [pderiv_monomial, monomial_mul, Finsupp.single_apply, C_mul']
    · refine ⟨-(a * b), neg_ne_zero.mpr (mul_ne_zero ha hb), ?_⟩
      simp [pderiv_monomial, monomial_mul, Finsupp.single_apply, C_mul']
