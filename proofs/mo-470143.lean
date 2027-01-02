import OMAStatements.S_mo_470143
open OMA.S_mo_470143

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace P470143
open MeasureTheory.Measure renaming dirac → δ

noncomputable def ν : Measure ℝ :=
  δ 1 + δ (-1) + δ 0 + δ 0

noncomputable def μ0 : Measure ℝ := (4 : ℝ≥0∞)⁻¹ • ν

lemma nuW : ν univ = 4 := by
  simp [ν]
  norm_num

instance : IsProbabilityMeasure μ0 := ⟨by
  rw [μ0, Measure.smul_apply, nuW, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma map_neg' : Measure.map (λ x : ℝ => -x) μ0 = μ0 := by
  have hm : Measurable (λ x : ℝ ↦ -x) := measurable_neg
  simp only [μ0, ν, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm]
  simp only [neg_neg, neg_zero]
  congr 1
  abel

lemma amW : ∀ᵐ x ∂μ0, x = 1 ∨ x = -1 ∨ x = 0 := by
  refine Measure.ae_smul_measure ?_ _
  simp [ν, ae_add_measure_iff, ae_dirac_eq]

lemma abW : ∀ᵐ x ∂μ0, |x| ≤ 1 := by
  filter_upwards [amW] with x hx
  rcases hx with rfl | rfl | rfl <;> norm_num

lemma intW (f : ℝ → ℝ) : ∫ x, f x ∂ν = f 1 + f (-1) + f 0 + f 0 := by
  have hi : ∀ a : ℝ, Integrable f (δ a) := λ a ↦ integrable_dirac (by simp)
  rw [ν, integral_add_measure (((hi 1).add_measure (hi _)).add_measure (hi 0)) (hi 0),
    integral_add_measure ((hi 1).add_measure (hi _)) (hi 0),
    integral_add_measure (hi 1) (hi _)]
  simp [integral_dirac]

lemma idW : ∫ x, x ∂μ0 = 0 := by
  rw [μ0, integral_smul_measure, intW (λ x ↦ x)]
  norm_num

lemma sqW : ∫ x, x ^ 2 ∂μ0 = 1 / 2 := by
  rw [μ0, integral_smul_measure, intW (λ x ↦ x ^ 2)]
  norm_num

lemma apW (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi (λ _ : Fin n => μ0)), ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (μ := λ _ : Fin n => μ0) i).quasiMeasurePreserving.tendsto_ae.eventually
    amW

lemma piW {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0) (k : ℕ) :
    ∃ z : ℤ, position w k = z := by
  have h (i) : ∃ z : ℤ, w i = z := by
    rcases hw i with e|e|e
    · exact ⟨1,by simpa⟩
    · exact ⟨-1,by simpa⟩
    · exact ⟨0,by simpa⟩
  choose z hz using h
  refine ⟨∑ i ∈ Finset.range k, if h : i < n then z ⟨i,h⟩ else 0,?_⟩
  simp [position,hz,apply_dite]

lemma key (m a : ℕ) (hma : m + 1 = a ^ 2) (w : Fin (m+1) → ℝ)
    (hw : ∀ i, w i = 1 ∨ w i = -1 ∨ w i = 0)
    (hs : w ∈ survives (n := m+1) m) :
    w ∈ survives (n := m+1) (m+1) := by
  intro j hj0 hjle
  rcases Nat.lt_or_ge j (m+1) with hlt | hge
  · exact hs j hj0 (by lia)
  · obtain rfl := le_antisymm hjle hge
    obtain ⟨z, hz⟩ := piW w hw m
    have hsplit : position w (m+1) =
        position w m + w (Fin.last m) := by
      simp only [position, Finset.sum_range_succ, dif_pos (Nat.lt_succ_self m)]
      rfl
    have hzm : (z : ℝ) ^ 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp [position] at hz
        simp [← hz]
      · have hb := hs m h0 le_rfl
        rw [hz] at hb
        simpa using (Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _)).1 hb
    have ha : (m : ℝ) + 1 = (a : ℝ) ^ 2 := by exact_mod_cast hma
    have hy : (z : ℝ) ^ 2 < (a : ℝ) ^ 2 := by linarith
    have hza : |z| < (a : ℤ) := by
      simpa using sq_lt_sq.1 (by exact_mod_cast hy : z ^ 2 < (a : ℤ) ^ 2)
    have hzaR : |(z : ℝ)| ≤ (a : ℝ) - 1 := by
      exact_mod_cast (by lia : |z| ≤ (a : ℤ) - 1)
    have he : |w (Fin.last m)| ≤ 1 := by
      rcases hw (Fin.last m) with h1 | h1 | h1 <;> rw [h1] <;> norm_num
    rw [hsplit,hz,Nat.cast_add,Nat.cast_one,ha,Real.sqrt_sq (Nat.cast_nonneg _)]
    exact (abs_add_le _ _).trans ((add_le_add hzaR he).trans_eq (sub_add_cancel _ _))

lemma loss_zero (a : ℕ) (ha : 1 ≤ a) : loss μ0 (a ^ 2) = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_pow 2 a ha)
  rw [hm]
  unfold loss
  simp only [Nat.add_sub_cancel]
  rw [measureReal_def, measureReal_def, sub_eq_zero]
  congr 1
  apply measure_congr
  rw [Filter.eventuallyEq_set]
  filter_upwards [apW (m+1)] with w hw
  constructor
  · exact key m a hm.symm w hw
  · intro hs j hj0 hjle; exact hs j hj0 (by lia)

end P470143

open P470143 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470143.main) := by
  intro h
  obtain ⟨g, n₀, -, hg⟩ := h μ0 inferInstance map_neg' abW
    idW sqW
  have h1 := hg ((n₀ + 1) ^ 2) (by nlinarith)
  rw [loss_zero (n₀ + 1) (by lia)] at h1
  linarith [h1.1, h1.2]
