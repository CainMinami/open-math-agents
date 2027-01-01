import OMAStatements.S_mo_491005_c2
open Matrix OMA.S_mo_491005_c2
open scoped Matrix.Norms.Operator NNReal

namespace Stability
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma row_le (M : Mat n) (i : Fin n) : ∑ j, |M i j| ≤ ‖M‖ := by
  rw [linfty_opNorm_def]
  have e := Finset.le_sup (f := fun k => ∑ j, ‖M k j‖₊) (Finset.mem_univ i)
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using
    (NNReal.coe_le_coe.mpr e)

lemma rows (M : Mat n) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ∑ j, |M i j| ≤ r) : ‖M‖ ≤ r := by
  rw [linfty_opNorm_def]
  change _ ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using! h i

lemma plus {f g : Fin n → ℝ} {s t : ℝ}
    (hf : ∑ i, |f i| ≤ s) (hg : ∑ i, |g i| ≤ t) :
    ∑ i, |f i + g i| ≤ s + t := by
  refine le_trans (Finset.sum_le_sum fun i _ => abs_add_le (f i) (g i)) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add hf hg

lemma spike (p : Fin n → Prop) [DecidablePred p] (u : ∀ i j, p i → p j → i = j)
    (f : Fin n → ℝ) (s : ℝ) (hs : 0 ≤ s) (b : ∀ i, |f i| ≤ s) :
    ∑ i, |if p i then f i else 0| ≤ s := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i, if_pos hi]
    · exact b i
    · intro j _ hj
      simp [show ¬p j from fun hj' => hj (u j i hj' hi)]
    · simp
  · push Not at h
    simpa [h] using hs

lemma pulse_le (r : Fin n → ℕ) (hr : Function.Injective r) (k : ℕ) (x : ℝ) :
    ∑ i, |pulse k (r i) x| ≤ |x| :=
  spike (fun i => r i = k) (fun _ _ h g => hr (h.trans g.symm))
    (fun _ => x) _ (abs_nonneg _) (fun _ => le_rfl)

lemma boundary (r : Fin n → ℕ) (hr : Function.Injective r) (k : ℕ) :
    ∑ i, |leftB k (r i)| ≤ 36 := by
  have p := pulse_le r hr
  unfold leftB
  by_cases h : k = 0
  · simp only [if_pos h]
    exact (plus (plus (plus (p 0 (-12)) (p 1 (27/2))) (p 2 (-276/37))) (p 3 3)).trans (by norm_num)
  simp only [if_neg h]
  by_cases g : k = 1
  · simp only [if_pos g]
    exact (plus (plus (plus (p 0 (-3)) (p 1 (-15/8))) (p 2 (174/37))) (p 3 (-3/2))).trans (by norm_num)
  simp only [if_neg g]
  by_cases e : k = 2
  · simp only [if_pos e]
    exact (plus (plus (p 1 (-3)) (p 2 (12/37))) (p 3 3)).trans (by norm_num)
  simp only [if_neg e]
  exact (plus (plus (p 2 (-3)) (p 3 (3/4))) (p 4 3)).trans (by norm_num)

lemma bBound : ‖(B n)ᵀ‖ ≤ 36 := by
  apply rows _ _ (by norm_num)
  intro j
  simp only [B, transpose_apply, of_apply]
  by_cases h : j.val < 4
  · simp only [if_pos h]
    exact boundary Fin.val Fin.val_injective _
  simp only [if_neg h]
  by_cases g : j.rev.val < 4
  · simp only [if_pos g, abs_neg]
    exact boundary (fun i : Fin n => i.rev.val) (by
      intro x y e
      simpa using congrArg Fin.rev (Fin.ext e : x.rev = y.rev)) _
  simp only [if_neg g]
  have p := pulse_le (n := n) Fin.val Fin.val_injective
  exact (plus (p (j.val - 1) (-3)) (p (j.val + 1) 3)).trans (by norm_num)

lemma aBound : ‖(6 : ℝ) • (1 : Mat n) - (A n)ᵀ‖ ≤ 17/4 := by
  rw [norm_sub_rev]
  apply rows _ _ (by norm_num)
  intro j
  have d := spike (fun i : Fin n => i = j) (fun _ _ h g => h.trans g.symm)
    (fun i => diagA (min i.val i.rev.val) - 6) (9/4) (by norm_num)
    (by intro i; unfold diagA; split_ifs <;> norm_num)
  have l := spike (fun i : Fin n => 4 ≤ i.val ∧ j.val + 1 = i.val)
    (by intros; omega) (fun _ => 1) 1 (by norm_num) (by simp)
  have u := spike (fun i : Fin n => 4 ≤ i.rev.val ∧ i.val + 1 = j.val)
    (by intros; omega) (fun _ => 1) 1 (by norm_num) (by simp)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((plus (plus d l) u).trans (by norm_num))
  simp only [Matrix.sub_apply, transpose_apply, A, of_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases e : i = j
  · subst i
    simp only [if_true, mul_one]
    exact le_of_eq (congrArg abs (by ring))
  · simp [e, Ne.symm e]

variable [Nonempty (Fin n)]

lemma gap (E : Mat n) (s δ : ℝ) (hd : 0 < δ) (h : δ + ‖E‖ ≤ |s|) :
    IsUnit (s • (1 : Mat n) - E) ∧ ‖(s • (1 : Mat n) - E)⁻¹‖ ≤ 1 / δ := by
  have hs : ‖E‖ < ‖s‖ := by rw [Real.norm_eq_abs]; linarith
  have hu : IsUnit (s • (1 : Mat n) - E) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact spectrum.mem_resolventSet_of_norm_lt hs
  refine ⟨hu, ?_⟩
  let M := s • (1 : Mat n) - E
  have he : s • M⁻¹ - E * M⁻¹ = 1 := by
    have hm := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
    change (s • (1 : Mat n) - E) * M⁻¹ = 1 at hm
    rwa [sub_mul, Matrix.smul_mul, one_mul] at hm
  have t := norm_sub_norm_le (s • M⁻¹) (E * M⁻¹)
  rw [he, norm_one, norm_smul, Real.norm_eq_abs] at t
  change ‖M⁻¹‖ ≤ 1 / δ
  apply (le_div_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_right h (norm_nonneg M⁻¹), norm_mul_le E M⁻¹]

omit [Nonempty (Fin n)] in
lemma dominance (E : Mat n) (s δ : ℝ) (h : δ + ‖E‖ ≤ |s|) (i : Fin n) :
    δ + ∑ j ∈ Finset.univ.erase i, |(s • (1 : Mat n) - E) i j| ≤
      |(s • (1 : Mat n) - E) i i| := by
  have he : ∑ j ∈ Finset.univ.erase i, |(s • (1 : Mat n) - E) i j| =
      ∑ j ∈ Finset.univ.erase i, |E i j| := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [one_apply, Ne.symm (Finset.mem_erase.mp hj).1]
  rw [he]
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, if_true, smul_eq_mul, mul_one]
  have t := row_le E i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at t
  have u := norm_sub_norm_le s (E i i)
  simp only [Real.norm_eq_abs] at u
  linarith

lemma xBound : ‖((A n)⁻¹ * B n)ᵀ‖ ≤ 21 := by
  have ha := gap ((6 : ℝ) • (1 : Mat n) - (A n)ᵀ) 6 (7/4)
    (by norm_num) (by norm_num; linarith [aBound (n := n)])
  rw [sub_sub_cancel] at ha
  rw [transpose_mul, transpose_nonsing_inv]
  exact (norm_mul_le _ _).trans ((mul_le_mul bBound ha.2 (norm_nonneg _) (by norm_num)).trans
    (by norm_num))

end Stability
open Stability

theorem OMA.solution : type_of% @OMA.S_mo_491005_c2.main := by
  intro n hn a b c d h δ _hh hd hp
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let X := ((A n)⁻¹ * B n)ᵀ
  let E := (a*d/h^2) • (X^2) + (b*d/h) • X
  have hx : ‖X‖ ≤ 21 := xBound
  have hx2 : ‖X^2‖ ≤ 21^2 := (norm_pow_le X 2).trans (by gcongr)
  rw [add_assoc] at hp
  have he : δ + ‖E‖ ≤ |1+c*d| := by
    refine le_trans (add_le_add le_rfl (norm_add_le _ _)) ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left hx2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))) hp
  simp only [sub_sub]
  exact ⟨dominance E _ _ he, gap E _ _ hd he⟩
