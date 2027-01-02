import OMAStatements.S_arxiv_2609_31910_c2
import Mathlib

namespace PlaceVal
open Polynomial

variable {k F Γ : Type} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation F Γ} {f : F}

lemma coeff_le (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (c : k) :
    v (algebraMap k F c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · exact (hk c h).le

/-- At a pole the leading term dominates. -/
lemma pole (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (hf : 1 < v f)
    {G : k[X]} (hG : G ≠ 0) : v (aeval f G) = v f ^ G.natDegree := by
  have h0 : (0 : Γ) < v f := zero_lt_one.trans hf
  have hlead : v (algebraMap k F G.leadingCoeff * f ^ G.natDegree) = v f ^ G.natDegree := by
    rw [map_mul, map_pow, hk _ (leadingCoeff_ne_zero.mpr hG), one_mul]
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  simp only [Algebra.smul_def]
  rw [Valuation.map_add_eq_of_lt_right, ← hlead]
  · rfl
  · change _ < v (algebraMap k F G.leadingCoeff * f ^ G.natDegree)
    rw [hlead]
    refine Valuation.map_sum_lt v (pow_ne_zero _ h0.ne') fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (algebraMap k F (G.coeff i)) * v f ^ i ≤ 1 * v f ^ i :=
          mul_le_mul_left (coeff_le hk _) _
      _ = v f ^ i := one_mul _
      _ < v f ^ G.natDegree := pow_lt_pow_right₀ hf (Finset.mem_range.mp hi)

/-- Away from poles all polynomial values are integral. -/
lemma integral (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (hf : v f ≤ 1) (G : k[X]) :
    v (aeval f G) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le v fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (coeff_le hk _) (pow_le_one' hf i)

lemma eq_one_of_mul {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb ?_
  calc (1 : Γ) = a * b := h.symm
    _ ≤ 1 * b := mul_le_mul_left ha _
    _ = b := one_mul b

lemma coprime_unit (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (hf : v f ≤ 1)
    {P c : k[X]} (hP : v (aeval f P) < 1) (h : IsCoprime P c) : v (aeval f c) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : aeval f b * aeval f c = 1 - aeval f a * aeval f P := by
    have := congrArg (aeval f) hab
    simp only [map_add, map_mul, map_one] at this
    linear_combination this
  have h2 : v (aeval f a * aeval f P) < 1 := by
    rw [map_mul]
    calc _ ≤ 1 * v (aeval f P) := mul_le_mul_left (integral hk hf a) _
      _ < 1 := by rwa [one_mul]
  refine eq_one_of_mul (integral hk hf b) (integral hk hf c) ?_
  rw [← map_mul, h1, Valuation.map_sub_eq_of_lt_left]
  · simp
  · simpa using h2

lemma all_units (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    (h : ∀ P : k[X], P.Monic → Irreducible P → v (aeval f P) = 1) :
    ∀ G : k[X], G ≠ 0 → v (aeval f G) = 1 := by
  intro G
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => absurd rfl h
  | unit u hu =>
    intro _
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    exact hk c hc.ne_zero
  | mul a i ha hi ih =>
    intro _
    have hl : i.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hi.ne_zero
    have hm := monic_mul_leadingCoeff_inv hi.ne_zero
    have hirr : Irreducible (i * C i.leadingCoeff⁻¹) :=
      (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)))).mpr hi
    have h1 := h _ hm hirr
    rw [map_mul, map_mul, aeval_C, hk _ (inv_ne_zero hl), mul_one] at h1
    rw [map_mul, map_mul, h1, ih ha, one_mul]

lemma mult_formula (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (hf : v f ≤ 1)
    {P : k[X]} (hP : Irreducible P) (hv : v (aeval f P) < 1) {G : k[X]} (hG : G ≠ 0) :
    v (aeval f G) = v (aeval f P) ^ multiplicity P G := by
  obtain ⟨c, hc, hnd⟩ :=
    (FiniteMultiplicity.of_not_isUnit hP.not_isUnit hG).exists_eq_pow_mul_and_not_dvd
  have hcop : IsCoprime P c := (hP.coprime_iff_not_dvd).mpr hnd
  conv_lhs => rw [hc]
  rw [map_mul, map_mul, map_pow, map_pow, coprime_unit hk hf hv hcop, mul_one]

end PlaceVal

open Polynomial PlaceVal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910_c2.main := by
  intro k F Γ _ _ _ _ v hk f
  refine ⟨?_, ?_, ?_⟩
  · intro hf G H hG hH
    have h0 : v f ≠ 0 := (zero_lt_one.trans hf).ne'
    rw [map_div₀, pole hk hf hG, pole hk hf hH, zpow_sub₀ h0, zpow_natCast, zpow_natCast]
  · intro hf
    by_cases h : ∀ P : k[X], P.Monic → Irreducible P → v (aeval f P) = 1
    · exact Or.inl (all_units hk h)
    · right
      push Not at h
      obtain ⟨P, hm, hi, hne⟩ := h
      have hlt : v (aeval f P) < 1 := lt_of_le_of_ne (integral hk hf P) hne
      refine ⟨⟨P, ⟨hm, hi, hlt⟩, ?_⟩, fun P' _ hi' hv' G hG => mult_formula hk hf hi' hv' hG⟩
      rintro P' ⟨hm', hi', hlt'⟩
      by_contra hPP
      have hcop : IsCoprime P P' := by
        refine hi.coprime_iff_not_dvd.mpr fun hd => hPP ?_
        exact (eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hd)).symm
      exact hlt'.ne (coprime_unit hk hf hlt hcop)
  · intro G hdeg hG
    have hG0 : G ≠ 0 := by rintro rfl; simp at hdeg
    have hf : v f ≤ 1 := by
      by_contra hcon
      have hcon := not_le.mp hcon
      rw [pole hk hcon hG0] at hG
      exact absurd (one_lt_pow₀ hcon hdeg.ne') hG.not_gt
    have key : ∀ (ι : Type) [Fintype ι] (H : ι → k[X]) (Q R : k[X]),
        ∏ i, H i = Q * G + R → v (aeval f R) = 1 → ∀ i, v (aeval f (H i)) = 1 := by
      intro ι _ H Q R hprod hR i
      classical
      have h1 : v (aeval f (∏ i, H i)) = 1 := by
        rw [hprod, map_add, Valuation.map_add_eq_of_lt_right, hR]
        rw [hR, map_mul, map_mul]
        calc _ ≤ 1 * v (aeval f G) := mul_le_mul_left (integral hk hf Q) _
          _ < 1 := by rwa [one_mul]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul] at h1
      exact eq_one_of_mul (integral hk hf _) (integral hk hf _) h1
    refine ⟨key, fun n hn => ?_⟩
    obtain ⟨H, hH⟩ := X_sub_C_dvd_sub_C_eval (a := n) (p := G)
    have := key (Fin 2) ![X - C n, H] 1 (-C (G.eval n))
      (by rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hH]; ring)
      (by rw [map_neg, Valuation.map_neg, aeval_C]; exact hk _ hn) 0
    simpa using this
