import OMAStatements.S_arxiv_1905_04761_c2
import Mathlib

open OMA.S_arxiv_1905_04761_c2

namespace W03A

theorem orbit_iff (n : ℕ) (z w : Fin n → ℂ) :
    SameOrbit n z w ↔ ((∀ i, ‖w i‖ = ‖z i‖) ∧ ∏ i, w i = ∏ i, z i) := by
  classical
  constructor
  · rintro ⟨t, ht, hp, hw⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [hw i, norm_mul, ht i, one_mul]
    · simp only [hw, Finset.prod_mul_distrib, hp, one_mul]
  · rintro ⟨hn, hp⟩
    have hz0 : ∀ i, z i = 0 → w i = 0 := by
      intro i hi
      have := hn i
      rw [hi, norm_zero] at this
      exact norm_eq_zero.mp this
    set s : Fin n → ℂ := fun i => if z i = 0 then 1 else w i / z i with hs
    have hsn : ∀ i, ‖s i‖ = 1 := by
      intro i
      simp only [hs]
      split_ifs with h
      · simp
      · rw [norm_div, hn i, div_self (norm_ne_zero_iff.mpr h)]
    have hsw : ∀ i, w i = s i * z i := by
      intro i
      simp only [hs]
      split_ifs with h
      · rw [h, mul_zero]; exact hz0 i h
      · rw [div_mul_cancel₀ _ h]
    by_cases hall : ∀ i, z i ≠ 0
    · refine ⟨s, hsn, ?_, hsw⟩
      have hzp : ∏ i, z i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hall i)
      have : ∏ i, w i = (∏ i, s i) * ∏ i, z i := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun i _ => hsw i)
      rw [hp] at this
      have h2 : (1 : ℂ) * ∏ i, z i = (∏ i, s i) * ∏ i, z i := by rw [one_mul]; exact this
      exact (mul_right_cancel₀ hzp h2).symm
    · push_neg at hall
      obtain ⟨k, hk⟩ := hall
      set P : ℂ := ∏ i ∈ Finset.univ.erase k, s i with hP
      have hPn : ‖P‖ = 1 := by
        rw [hP, norm_prod]; exact Finset.prod_eq_one (fun i _ => hsn i)
      have hP0 : P ≠ 0 := by
        intro h; rw [h, norm_zero] at hPn; exact zero_ne_one hPn
      refine ⟨fun i => if i = k then P⁻¹ else s i, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs
        · rw [norm_inv, hPn, inv_one]
        · exact hsn i
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [if_pos rfl]
        have : ∏ i ∈ Finset.univ.erase k, (if i = k then P⁻¹ else s i) = P := by
          rw [hP]
          refine Finset.prod_congr rfl (fun i hi => ?_)
          rw [if_neg (Finset.ne_of_mem_erase hi)]
        rw [this, if_pos trivial, inv_mul_cancel₀ hP0]
      · intro i
        dsimp only
        split_ifs with h
        · subst h; rw [hk, mul_zero]; exact hz0 i hk
        · exact hsw i

theorem image_iff (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ) (c : ℂ) :
    ((∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = a i) ∧ ∏ i, z i = c) ↔
      ((∀ i, 0 ≤ a i) ∧ ‖c‖ = ∏ i, a i)) := by
  classical
  constructor
  · rintro ⟨z, hz, hc⟩
    refine ⟨fun i => hz i ▸ norm_nonneg _, ?_⟩
    rw [← hc, norm_prod]
    exact Finset.prod_congr rfl (fun i _ => hz i)
  · rintro ⟨ha, hc⟩
    have hcast : ((∏ i, a i : ℝ) : ℂ) = ∏ i, (a i : ℂ) := by push_cast; rfl
    by_cases h0 : c = 0
    · refine ⟨fun i => (a i : ℂ), fun i => ?_, ?_⟩
      · simp [abs_of_nonneg (ha i)]
      · rw [← hcast, ← hc, h0, norm_zero, Complex.ofReal_zero]
    · let k : Fin n := ⟨0, hn⟩
      let u : ℂ := c / (‖c‖ : ℂ)
      have hcn : (‖c‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr h0)
      have hu : ‖u‖ = 1 := by
        simp only [u, norm_div, Complex.norm_real, norm_norm]
        exact div_self (norm_ne_zero_iff.mpr h0)
      refine ⟨fun i => (a i : ℂ) * (if i = k then u else 1), fun i => ?_, ?_⟩
      · rw [norm_mul]
        split_ifs
        · rw [hu, mul_one]; simp [abs_of_nonneg (ha i)]
        · rw [norm_one, mul_one]; simp [abs_of_nonneg (ha i)]
      · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k),
          ← hcast, ← hc]
        simp only [u]
        field_simp

end W03A

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761_c2.main :=
  ⟨W03A.orbit_iff, W03A.image_iff⟩
