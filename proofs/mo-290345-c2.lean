import OMAStatements.S_mo_290345_c2
open MeasureTheory Set Polynomial OMA.S_mo_290345_c2

private def slice {n : ℕ} (r : ℝ) (u : ℂ) : Set (Point n) :=
  {z | z none = r * u ∧ ∀ i : Fin n, ‖z (some i)‖ = r}

private theorem bigSlice {n : ℕ} {r : ℝ} (hr : 0 < r) (u : ℂ) :
    ENNReal.ofReal r ^ n ≤ μH[(n : ℝ)] (slice (n := n) r u) := by
  let p : Point n → Fin n → ℝ := fun z i => (z (some i)).re
  have hp : LipschitzWith 1 p := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Real.dist_eq]
    exact (Complex.abs_re_le_norm (x (some i) - y (some i))).trans
      (by rw [← dist_eq_norm]; exact dist_le_pi_dist x y (some i))
  let B : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 r)
  have hB : B ⊆ p '' slice r u := by
    intro x hx
    let z : Point n
      | none => r * u
      | some i => ⟨x i, Real.sqrt (r ^ 2 - x i ^ 2)⟩
    refine ⟨z, ⟨rfl, fun i => ?_⟩, rfl⟩
    obtain ⟨ha,hb⟩ := hx i (mem_univ _)
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (x i * x i + Real.sqrt (r ^ 2 - x i ^ 2) *
      Real.sqrt (r ^ 2 - x i ^ 2)) = r
    rw [Real.mul_self_sqrt (by nlinarith), show x i * x i + (r ^ 2 - x i ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr.le]
  have hv : μH[(n : ℝ)] B = ENNReal.ofReal r ^ n := by
    have he := hausdorffMeasure_pi_real (ι := Fin n)
    rw [Fintype.card_fin] at he
    unfold B
    rw [he, volume_pi_pi]
    simp [Real.volume_Icc]
  rw [← hv]
  refine (measure_mono hB).trans ?_
  simpa using hp.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity) (slice r u)

private def exampleFn (n N : ℕ) (z : Point n) : ℂ :=
  (1 + z none ^ N) * ∏ i : Fin n, z (some i)

private theorem nonmono (n N : ℕ) (hN : 0 < N) : ¬ IsMonomial (exampleFn n N) := by
  rintro ⟨c,k,h⟩
  have h1 := h (fun _ => 1)
  simp [exampleFn] at h1
  have h0 := h (fun i => if i = none then 0 else 1)
  rw [Fintype.prod_option] at h0
  by_cases hk : k none = 0
  · simp [exampleFn, zero_pow hN.ne', hk, ← h1] at h0
  · simp [exampleFn, zero_pow hN.ne', zero_pow hk] at h0

theorem OMA.solution : type_of% @OMA.S_mo_290345_c2.main := by
  classical
  intro n N hN
  refine ⟨exampleFn n N, ?_, nonmono n N hN, ?_⟩
  · unfold exampleFn
    fun_prop
  constructor
  · ext z
    constructor
    · intro hz
      exact Set.mem_singleton_iff.mpr (funext fun i => norm_eq_zero.mp (hz.1 i))
    · rintro (rfl : z = 0)
      refine ⟨by simp, fun w hw => ?_⟩
      have : w = 0 := funext fun i => norm_le_zero_iff.mp (hw i)
      rw [this]
  intro r hr
  let S := nthRootsFinset N (1 : ℂ)
  have hc : S.card = N := (Complex.isPrimitiveRoot_exp N hN.ne').card_nthRootsFinset
  have hd : (S : Set ℂ).PairwiseDisjoint (slice (n := n) r) := by
    intro u _ v _ huv
    refine Set.disjoint_left.mpr fun z hu hv => huv ?_
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (hu.1.symm.trans hv.1)
  have hm : ∀ u ∈ S, MeasurableSet (slice (n := n) r u) := by
    intro u _
    unfold slice
    rw [setOf_and, setOf_forall]
    apply IsClosed.measurableSet
    exact (isClosed_eq (continuous_apply none) continuous_const).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_apply (some i)).norm continuous_const)
  calc
    _ = ∑ _u ∈ S, ENNReal.ofReal r ^ n := by simp [hc]
    _ ≤ ∑ u ∈ S, μH[(n : ℝ)] (slice (n := n) r u) :=
      Finset.sum_le_sum fun u _ => bigSlice hr u
    _ = μH[(n : ℝ)] (⋃ u ∈ S, slice (n := n) r u) := (measure_biUnion_finset hd hm).symm
    _ ≤ _ := by
      apply measure_mono
      intro z hz
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
      have huN := (mem_nthRootsFinset hN (1 : ℂ)).mp hu
      obtain ⟨hz0,hzS⟩ := hz
      constructor
      · rintro (_|i)
        · rw [hz0, norm_mul, Complex.norm_eq_one_of_pow_eq_one huN hN.ne',
            mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        · exact hzS i
      intro w hw
      unfold exampleFn
      rw [norm_mul, norm_mul, norm_prod, norm_prod, hz0, mul_pow, huN, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact (norm_add_le _ _).trans (by
          rw [Complex.ofReal_one, norm_one, norm_pow]
          exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hw none) N) _)
      · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
          (hw (some i)).trans_eq (hzS i).symm
