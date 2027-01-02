import OMAStatements.S_mo_353752_c2
import Mathlib

/-! Proof of upper semicontinuity after the answer of Fedor Petrov on MathOverflow 353752; the failure of the triangle inequality was first shown by xor2k. -/

namespace OMA.P353752c2

open OMA.S_mo_353752_c2

variable {n : ℕ}

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable abbrev eC (n : ℕ) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)

theorem opNorm_nonneg (X : M n) : 0 ≤ opNorm X := norm_nonneg _

theorem opNorm_mul_le (A X : M n) : opNorm (A * X) ≤ opNorm A * opNorm X := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

/-- A singular `1 - A X` forces `1 ≤ ‖A‖ ‖X‖`. -/
theorem one_le_of_det (A X : M n) (h : (1 - A * X).det = 0) :
    1 ≤ opNorm A * opNorm X := by
  by_contra hlt
  push Not at hlt
  have h1 : ‖(eC n) (A * X)‖ < 1 := lt_of_le_of_lt (opNorm_mul_le A X) hlt
  have hu : IsUnit (1 - (eC n) (A * X)) := (Units.oneSub _ h1).isUnit
  have hu2 : IsUnit ((eC n) (1 - A * X)) := by
    rw [map_sub, map_one]; exact hu
  have hu3 : IsUnit (1 - A * X) := by
    have := hu2.map (eC n).symm
    simpa using this
  rw [Matrix.isUnit_iff_isUnit_det, h] at hu3
  exact not_isUnit_zero hu3

def S (E : Submodule ℂ (M n)) (A : M n) : Set ℝ :=
  {r : ℝ | ∃ X ∈ E, opNorm X = r ∧ (1 - A * X).det = 0}

theorem mu_eq (E : Submodule ℂ (M n)) (A : M n) : mu E A = 1 / sInf (S E A) := rfl

theorem S_bdd (E : Submodule ℂ (M n)) (A : M n) : BddBelow (S E A) :=
  ⟨0, by rintro r ⟨X, -, rfl, -⟩; exact opNorm_nonneg X⟩

theorem sInf_nonneg (E : Submodule ℂ (M n)) (A : M n) : 0 ≤ sInf (S E A) :=
  Real.sInf_nonneg (by rintro r ⟨X, -, rfl, -⟩; exact opNorm_nonneg X)

theorem mu_nonneg (E : Submodule ℂ (M n)) (A : M n) : 0 ≤ mu E A := by
  rw [mu_eq]; exact div_nonneg zero_le_one (sInf_nonneg E A)

/-- The infimum is positive as soon as the set is nonempty. -/
theorem sInf_pos (E : Submodule ℂ (M n)) (A : M n) (hne : (S E A).Nonempty) :
    0 < sInf (S E A) := by
  obtain ⟨r0, X0, hX0E, hr0, h0⟩ := hne
  have hA : 0 < opNorm A := by
    have := one_le_of_det A X0 h0
    rcases (opNorm_nonneg A).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at this; linarith
  have : 1 / opNorm A ≤ sInf (S E A) := by
    apply le_csInf (show (S E A).Nonempty from ⟨r0, X0, hX0E, hr0, h0⟩)
    rintro r ⟨X, -, rfl, hX⟩
    have := one_le_of_det A X hX
    rw [div_le_iff₀ hA]; linarith
  exact lt_of_lt_of_le (by positivity) this

/-- Lemma A. -/
theorem le_mu_of (E : Submodule ℂ (M n)) (A : M n) {t : ℝ} (ht : 0 < t)
    (h : ∃ X ∈ E, opNorm X ≤ t ∧ (1 - A * X).det = 0) : 1 / t ≤ mu E A := by
  obtain ⟨X, hXE, hXt, hX⟩ := h
  have hmem : opNorm X ∈ S E A := ⟨X, hXE, rfl, hX⟩
  have hpos := sInf_pos E A ⟨_, hmem⟩
  have hle : sInf (S E A) ≤ t := le_trans (csInf_le (S_bdd E A) hmem) hXt
  rw [mu_eq]
  exact one_div_le_one_div_of_le hpos hle

/-- Lemma B. -/
theorem exists_of_le_mu (E : Submodule ℂ (M n)) (A : M n) {y y' : ℝ} (hy' : 0 < y')
    (hyy : y' < y) (h : y ≤ mu E A) :
    ∃ X ∈ E, opNorm X ≤ 1 / y' ∧ (1 - A * X).det = 0 := by
  have hmu : 0 < mu E A := by linarith
  rw [mu_eq] at hmu h
  have hs : 0 < sInf (S E A) := by
    rcases (sInf_nonneg E A).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hmu; simp at hmu
  have hne : (S E A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sInf_empty] at hs
    exact lt_irrefl _ hs
  have hlt : sInf (S E A) < 1 / y' := by
    have h1 : sInf (S E A) ≤ 1 / y := by
      rw [le_div_iff₀ (by linarith)]
      rw [le_div_iff₀ hs] at h
      linarith
    have h2 : 1 / y < 1 / y' := one_div_lt_one_div_of_lt hy' hyy
    linarith
  obtain ⟨r, ⟨X, hXE, rfl, hX⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨X, hXE, hr.le, hX⟩

/-- The set of matrices admitting a witness of norm at most `t`. -/
def C (E : Submodule ℂ (M n)) (t : ℝ) : Set (M n) :=
  {A | ∃ X ∈ E, opNorm X ≤ t ∧ (1 - A * X).det = 0}

theorem continuous_eC : Continuous (eC n) :=
  LinearMap.continuous_of_finiteDimensional (eC n).toAlgEquiv.toLinearEquiv.toLinearMap

theorem continuous_eC_symm : Continuous (eC n).symm :=
  LinearMap.continuous_of_finiteDimensional (eC n).toAlgEquiv.toLinearEquiv.symm.toLinearMap

theorem continuous_opNorm : Continuous (fun X : M n => opNorm X) :=
  continuous_norm.comp continuous_eC

/-- The witnesses of norm at most `t` form a compact set. -/
theorem isCompact_K (E : Submodule ℂ (M n)) (t : ℝ) :
    IsCompact {X : M n | X ∈ E ∧ opNorm X ≤ t} := by
  have hball : IsCompact ((eC n).symm '' Metric.closedBall 0 t) :=
    (isCompact_closedBall 0 t).image continuous_eC_symm
  have hE : IsClosed (E : Set (M n)) := Submodule.closed_of_finiteDimensional E
  have heq : {X : M n | X ∈ E ∧ opNorm X ≤ t} =
      ((eC n).symm '' Metric.closedBall 0 t) ∩ (E : Set (M n)) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Metric.mem_closedBall,
      dist_zero_right, SetLike.mem_coe]
    constructor
    · rintro ⟨hXE, hX⟩
      exact ⟨⟨eC n X, hX, by simp⟩, hXE⟩
    · rintro ⟨⟨Y, hY, rfl⟩, hXE⟩
      refine ⟨hXE, ?_⟩
      unfold opNorm
      simpa using hY
  rw [heq]
  exact hball.inter_right hE

theorem isClosed_C (E : Submodule ℂ (M n)) (t : ℝ) : IsClosed (C E t) := by
  set K := {X : M n | X ∈ E ∧ opNorm X ≤ t}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_K E t)
  have hF : IsClosed {p : M n × K | (1 - p.1 * (p.2 : M n)).det = 0} := by
    apply isClosed_eq _ continuous_const
    apply Continuous.matrix_det
    exact continuous_const.sub (continuous_fst.matrix_mul (continuous_subtype_val.comp continuous_snd))
  have himg := isClosedMap_fst_of_compactSpace _ hF
  convert himg using 1
  ext A
  simp only [C, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨X, hXE, hXt, hX⟩
    exact ⟨A, ⟨X, hXE, hXt⟩, hX, rfl⟩
  · rintro ⟨A', ⟨X, hXE, hXt⟩, hX, rfl⟩
    exact ⟨X, hXE, hXt, hX⟩

theorem usc (E : Submodule ℂ (M n)) : UpperSemicontinuous (mu E) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy : y ≤ 0
  · have : mu E ⁻¹' Set.Ici y = Set.univ := by
      ext A; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      exact le_trans hy (mu_nonneg E A)
    rw [this]; exact isClosed_univ
  push Not at hy
  have heq : mu E ⁻¹' Set.Ici y = ⋂ y' ∈ Set.Ioo 0 y, C E (1 / y') := by
    ext A
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, Set.mem_Ioo]
    constructor
    · rintro h y' ⟨h0, h1⟩
      exact exists_of_le_mu E A h0 h1 h
    · intro h
      by_contra hlt
      push Not at hlt
      set y' := (max (mu E A) 0 + y) / 2 with hy'
      have hm : max (mu E A) 0 < y := max_lt hlt hy
      have h0 : 0 < y' := by
        have := le_max_right (mu E A) 0
        rw [hy']; linarith
      have h1 : y' < y := by rw [hy']; linarith
      have h2 : mu E A < y' := by
        have := le_max_left (mu E A) 0
        rw [hy']; linarith
      have h3 := le_mu_of E A (by positivity) (h y' ⟨h0, h1⟩)
      rw [one_div_one_div] at h3
      linarith
  rw [heq]
  exact isClosed_biInter fun y' _ => isClosed_C E _

/-! The triangle inequality fails: scalar matrices, where mu_E is the spectral radius. -/

noncomputable def E0 : Submodule ℂ (M 2) := Submodule.span ℂ {1}

noncomputable def N1 : M 2 := !![0, 1; 0, 0]
noncomputable def N2 : M 2 := !![0, 0; 1, 0]

theorem opNorm_smul_one (c : ℂ) : opNorm (c • (1 : M 2)) = ‖c‖ := by
  simp [opNorm, norm_smul]

theorem mem_E0 (X : M 2) : X ∈ E0 ↔ ∃ c : ℂ, c • (1 : M 2) = X :=
  Submodule.mem_span_singleton

theorem S_N1 : S E0 N1 = ∅ := by
  ext r
  simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨X, hX, -, hdet⟩
  obtain ⟨c, rfl⟩ := (mem_E0 X).mp hX
  rw [Matrix.det_fin_two] at hdet
  simp [N1, Matrix.sub_apply] at hdet

theorem S_N2 : S E0 N2 = ∅ := by
  ext r
  simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨X, hX, -, hdet⟩
  obtain ⟨c, rfl⟩ := (mem_E0 X).mp hX
  rw [Matrix.det_fin_two] at hdet
  simp [N2, Matrix.sub_apply] at hdet

theorem S_sum : S E0 (N1 + N2) = {1} := by
  ext r
  simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨X, hX, rfl, hdet⟩
    obtain ⟨c, rfl⟩ := (mem_E0 X).mp hX
    rw [Matrix.det_fin_two] at hdet
    simp [N1, N2, Matrix.sub_apply] at hdet
    rw [opNorm_smul_one]
    have hc : c ^ 2 = 1 := by linear_combination -hdet
    have hn : ‖c‖ ^ 2 = 1 := by rw [← norm_pow, hc, norm_one]
    have h0 := norm_nonneg c
    nlinarith
  · rintro rfl
    refine ⟨(1 : ℂ) • (1 : M 2), (mem_E0 _).mpr ⟨1, rfl⟩, by rw [opNorm_smul_one]; simp, ?_⟩
    rw [Matrix.det_fin_two]
    simp [N1, N2, Matrix.sub_apply]

theorem not_triangle : ¬ ∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A B : Matrix (Fin n) (Fin n) ℂ), mu E (A + B) ≤ mu E A + mu E B := by
  intro h
  have := h 2 E0 N1 N2
  rw [mu_eq, mu_eq, mu_eq, S_N1, S_N2, S_sum, Real.sInf_empty, csInf_singleton] at this
  norm_num at this

theorem solution_body :
    (∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)), UpperSemicontinuous (mu E)) ∧
    ¬ ∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
        (A B : Matrix (Fin n) (Fin n) ℂ), mu E (A + B) ≤ mu E A + mu E B :=
  ⟨fun _ E => usc E, not_triangle⟩

end OMA.P353752c2

theorem OMA.solution : type_of% @OMA.S_mo_353752_c2.main := OMA.P353752c2.solution_body
