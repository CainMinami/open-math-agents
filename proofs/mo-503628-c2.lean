import OMAStatements.S_mo_503628_c2

open Matrix Unitary OMA.S_mo_503628_c2

private theorem ray {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian)
    {a b : ℝ} (ha : ∀ i, a ≤ h.eigenvalues i) (hb : ∀ i, h.eigenvalues i ≤ b)
    (v : Fin n → ℝ) :
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ v) := by
  let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  let w := Uᵀ *ᵥ v
  have hu : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using coe_mul_star_self h.eigenvectorUnitary
  have hv : v ᵥ* U = w := by unfold w; rw [← vecMul_transpose Uᵀ, transpose_transpose]
  have hn : v ⬝ᵥ v = w ⬝ᵥ w := by
    rw [← hv, ← dotProduct_mulVec, hv, show w = Uᵀ *ᵥ v from rfl, mulVec_mulVec, hu, one_mulVec]
  have hd : A = U * diagonal h.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h.spectral_theorem
  rw [hn, hd, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v U, hv]
  change a * (w ⬝ᵥ w) ≤ w ⬝ᵥ (diagonal h.eigenvalues *ᵥ w) ∧
    w ⬝ᵥ (diagonal h.eigenvalues *ᵥ w) ≤ b * (w ⬝ᵥ w)
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (ha i) (sq_nonneg (w i))]
  · exact Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (hb i) (sq_nonneg (w i))]

theorem OMA.solution : type_of% @OMA.S_mo_503628_c2.main := by
  intro X inst x _hx c B _hc N hN rows cut n hn
  have hp : 0 < n := hN.trans_le hn
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hp
  let : NeZero n := ⟨hp.ne'⟩
  let A := sqDist x n
  have h : A.IsHermitian := by
    ext i j
    simp [A, sqDist, dist_comm]
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ h.eigenvalues Finset.univ_nonempty
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  have lower := fun i => hl i (Finset.mem_univ i)
  have upper := fun i => hu i (Finset.mem_univ i)
  have bound (k : Fin n) : |h.eigenvalues k| ≤ B * n := by
    have he : Module.End.HasEigenvalue A.toLin' (h.eigenvalues k) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
      exact h.eigenvalues_mem_spectrum_real k
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball he
    have hz : A i i = 0 := by simp [A, sqDist]
    rw [Metric.mem_closedBall, Real.dist_eq, hz, sub_zero] at hi
    apply hi.trans
    calc
      _ ≤ ∑ j, ‖A i j‖ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)
      _ = ∑ j, A i j := Finset.sum_congr rfl fun j _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A i j from sq_nonneg _)]
      _ ≤ B * n := rows n hn i
  refine ⟨h.eigenvalues l, h.eigenvalues u, ?_, ?_, (abs_le.mp (bound l)).1, ?_, ?_,
    (abs_le.mp (bound u)).2⟩
  · rw [h.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨l, rfl⟩, by rintro _ ⟨i, rfl⟩; exact lower i⟩
  · rw [h.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨u, rfl⟩, by rintro _ ⟨i, rfl⟩; exact upper i⟩
  · obtain ⟨s, hs⟩ := cut n hn
    let v : Fin n → ℝ := fun i => if s i then 1 else -1
    have hv : v ⬝ᵥ v = (n : ℝ) := by
      have e (i : Fin n) : v i * v i = 1 := by unfold v; split <;> norm_num
      simp [dotProduct, e]
    have hq : -(v ⬝ᵥ (A *ᵥ v)) ≥ c * (n : ℝ)^2 := by
      apply hs.trans
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply le_of_eq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      cases hi : s i <;> cases hj : s j <;> simp [v, hi, hj, A]
    have hr := (ray h lower upper v).1
    rw [hv] at hr
    apply le_of_mul_le_mul_right _ hnr
    nlinarith
  · obtain ⟨s, hs⟩ := cut n hn
    let v : Fin n → ℝ := fun _ => 1
    have hv : v ⬝ᵥ v = (n : ℝ) := by simp [dotProduct, v]
    have hq : c * (n : ℝ)^2 ≤ v ⬝ᵥ (A *ᵥ v) := by
      apply hs.trans
      simp only [mulVec, dotProduct, v, one_mul, mul_one]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      change (if s i = s j then -(A i j) else A i j) ≤ A i j
      split
      · exact neg_le_self (sq_nonneg _)
      · exact le_rfl
    have hr := (ray h lower upper v).2
    rw [hv] at hr
    apply le_of_mul_le_mul_right _ hnr
    nlinarith
