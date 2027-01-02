import OMAStatements.S_arxiv_2611_25844_c2
import Mathlib

namespace Lane3KA.Arxiv261125844

open OMA.S_arxiv_2611_25844_c2

lemma radius_pos {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < radius x := by
  have hpos : 0 < 1 - x ^ 2 := by
    obtain ⟨h1, h2⟩ := hx
    nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  unfold radius
  positivity

/-- The sinc computation. Its tactic steps are taken, with small changes, from the parent edition's
merged proof (upstream proofs/arxiv-2611.25844.lean); this step is not claimed as new. -/
lemma ft_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (z : ℝ) :
    ft x z = (Real.sinc (z * radius x) : ℂ) := by
  have hrpos := radius_pos hx
  unfold ft
  set r := radius x with hrdef
  have hint : ∫ ξ in -r..r, Complex.exp ((z * ξ : ℝ) * Complex.I) =
      2 * (r : ℂ) * (Real.sinc (z * r) : ℂ) := by
    by_cases hz : z = 0
    · subst hz
      simp
      ring
    · have := intervalIntegral.integral_comp_mul_left (a := -r) (b := r)
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hz
      beta_reduce at this
      rw [this, mul_neg, integral_exp_mul_I_eq_sinc]
      have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
      rw [Complex.real_smul]
      push_cast
      field_simp
  rw [hint]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  field_simp

lemma sinc_eq_zero_iff (y : ℝ) : Real.sinc y = 0 ↔ y ≠ 0 ∧ ∃ k : ℤ, (k : ℝ) * Real.pi = y := by
  by_cases hy : y = 0
  · subst hy
    simp [Real.sinc_zero]
  · rw [Real.sinc_of_ne_zero hy, div_eq_zero_iff, Real.sin_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact ⟨hy, h⟩
      · exact absurd h hy
    · rintro ⟨_, h⟩
      exact Or.inl h

lemma sinc_int_mul_pi (n : ℤ) : Real.sinc ((n : ℝ) * Real.pi) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp [Real.sinc_zero]
  · have hne : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Real.pi_ne_zero
    rw [Real.sinc_of_ne_zero hne, Real.sin_int_mul_pi, zero_div]

lemma expo_mul_conj (x : ℝ) (k l : ℤ) (ξ : ℝ) :
    expo x k ξ * (starRingEnd ℂ) (expo x l ξ) =
      Complex.exp ((((k - l : ℤ) : ℝ) * Real.pi / radius x * ξ : ℝ) * Complex.I) := by
  unfold expo
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp; ring

end Lane3KA.Arxiv261125844

open Lane3KA.Arxiv261125844 OMA.S_arxiv_2611_25844_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844_c2.main := by
  intro x hx
  have hrpos := radius_pos hx
  refine ⟨?_, ?_⟩
  · intro z
    rw [ft_eq hx z, Complex.ofReal_eq_zero, sinc_eq_zero_iff]
    constructor
    · rintro ⟨hne, k, hk⟩
      refine ⟨k, ?_, ?_⟩
      · rintro rfl
        apply hne
        rw [← hk]
        simp
      · field_simp
        linarith
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, k, ?_⟩
      · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        field_simp
        exact mul_ne_zero this Real.pi_ne_zero
      · field_simp
  · intro k l
    have h1 : (∫ ξ in -radius x..radius x, expo x k ξ * (starRingEnd ℂ) (expo x l ξ)) /
        (2 * (radius x : ℂ)) = ft x (((k - l : ℤ) : ℝ) * Real.pi / radius x) := by
      unfold ft
      congr 1
      apply intervalIntegral.integral_congr
      intro ξ _
      exact expo_mul_conj x k l ξ
    rw [h1, ft_eq hx]
    have h2 : ((k - l : ℤ) : ℝ) * Real.pi / radius x * radius x = ((k - l : ℤ) : ℝ) * Real.pi := by
      field_simp
    rw [h2, sinc_int_mul_pi]
    by_cases hkl : k = l
    · subst hkl
      simp
    · have : k - l ≠ 0 := sub_ne_zero.mpr hkl
      simp [hkl, this]
