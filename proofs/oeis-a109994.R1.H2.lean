import OMAReductions.R_oeis_a109994_R1

-- Step oeis-a109994.R1.H2
-- Reduction by @austinfm. Proof written by Claude Code (Claude Opus) agents.
-- Leading coefficients 4, 8, 32 are positive. The linear polynomials have coprime coefficients,
-- so they are irreducible; 32X^2+12X-1 is primitive (constant term -1) and has no rational root
-- (a root x would give (16x+3)^2 = 17), so it is irreducible over Q and hence over Z (Gauss).
-- Admissibility: at n = 0 the values are 1, 1, -1, divisible by no prime.

open Polynomial

namespace OMA.SolA109994H2

lemma natDeg_lin (a : ℤ) (ha : a ≠ 0) : (C a * X + 1 : ℤ[X]).natDegree = 1 := by
  compute_degree!

lemma lc_lin (a : ℤ) (ha : a ≠ 0) : (C a * X + 1 : ℤ[X]).leadingCoeff = a := by
  rw [leadingCoeff, natDeg_lin a ha]; simp [coeff_one]

lemma natDeg_quad : (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]).natDegree = 2 := by
  compute_degree!

lemma lc_quad : (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]).leadingCoeff = 32 := by
  rw [leadingCoeff, natDeg_quad]; simp [coeff_X, coeff_one]

lemma irr_lin (a : ℤ) (ha : a ≠ 0) : Irreducible (C a * X + 1 : ℤ[X]) := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · rw [degree_eq_natDegree, natDeg_lin a ha]; rfl
    intro h; have := natDeg_lin a ha; rw [h] at this; simp at this
  · simpa [coeff_X, coeff_one] using isRelPrime_one_left (x := a)

lemma no_sq17 (q : ℚ) : q * q ≠ 17 := by
  intro h
  have hi : Irrational (Real.sqrt ((17 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
  have h2 : Real.sqrt ((17 : ℕ) : ℝ) = ((|q| : ℚ) : ℝ) := by
    rw [show ((17 : ℕ) : ℝ) = (q : ℝ) * (q : ℝ) by exact_mod_cast h.symm, Real.sqrt_mul_self_eq_abs]
    push_cast; rfl
  exact hi.ne_rat _ h2

lemma irr_quad : Irreducible (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]) := by
  have hprim : (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]).IsPrimitive := by
    intro r hr
    have h0 := (C_dvd_iff_dvd_coeff r _).mp hr 0
    simp [coeff_X, coeff_one] at h0
    exact isUnit_of_dvd_one h0
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDeg_quad]; decide
  · intro x hx
    simp at hx
    apply no_sq17 (16 * x + 3)
    linear_combination 8 * hx

end OMA.SolA109994H2

open OMA.SolA109994H2 in
theorem OMA.solution : OMA.R_oeis_a109994_R1.H2 := by
  unfold OMA.R_oeis_a109994_R1.H2
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · show 0 < (C 4 * X + 1 : ℤ[X]).leadingCoeff; rw [lc_lin 4 (by norm_num)]; norm_num
    · show 0 < (C 8 * X + 1 : ℤ[X]).leadingCoeff; rw [lc_lin 8 (by norm_num)]; norm_num
    · show 0 < (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]).leadingCoeff; rw [lc_quad]; norm_num
  · intro i; fin_cases i
    · exact irr_lin 4 (by norm_num)
    · exact irr_lin 8 (by norm_num)
    · exact irr_quad
  · intro ℓ hℓ
    refine ⟨0, ?_⟩
    have h1 : ¬ (ℓ : ℤ) ∣ 1 := by
      intro h; have := Int.natCast_dvd_natCast.mp (show (ℓ : ℤ) ∣ ((1 : ℕ) : ℤ) by simpa using h); exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
    intro i; fin_cases i
    · show ¬ (ℓ : ℤ) ∣ (C 4 * X + 1 : ℤ[X]).eval ((0:ℕ):ℤ); simpa using h1
    · show ¬ (ℓ : ℤ) ∣ (C 8 * X + 1 : ℤ[X]).eval ((0:ℕ):ℤ); simpa using h1
    · show ¬ (ℓ : ℤ) ∣ (C 32 * X ^ 2 + C 12 * X - 1 : ℤ[X]).eval ((0:ℕ):ℤ); simpa using h1
