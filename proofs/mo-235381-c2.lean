import OMAStatements.S_mo_235381_c2
open MeasureTheory Set OMA.S_mo_235381_c2
open scoped BoundedContinuousFunction ContDiff

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem squareSupport {n : ℕ} {u : Space n → ℝ} (h : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) := by
  simp only [sq]
  exact h.mul_left (f := u)

private theorem existsTest (n : ℕ) : (tests n).Nonempty := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ (fun x => b x) := b.contDiff
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  let I := ∫ x, b x ^ 2
  have hp : 0 < I := by
    apply (hb.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (squareSupport b.hasCompactSupport) (fun x => sq_nonneg _) (x := 0)
    simp [h0]
  refine ⟨fun x => (Real.sqrt I)⁻¹ * b x, contDiff_const.mul hb,
    b.hasCompactSupport.mul_left (f := fun _ => (Real.sqrt I)⁻¹), ?_⟩
  simp only [mul_pow, inv_pow, Real.sq_sqrt hp.le, integral_const_mul]
  exact inv_mul_cancel₀ hp.ne'

variable {n : ℕ}

private noncomputable def energy (V : Space n →ᵇ ℝ) (u : Space n → ℝ) :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2

private theorem compareEnergy (V W : Space n →ᵇ ℝ) {u : Space n → ℝ} (hu : u ∈ tests n) :
    energy V u ≤ energy W u + ‖V - W‖ := by
  obtain ⟨hd, hc, hn⟩ := hu
  have hs := squareSupport hc
  have hcont : Continuous (fun x => u x ^ 2) := hd.continuous.pow 2
  have hi (A : Space n →ᵇ ℝ) : Integrable (fun x => A x * u x ^ 2) :=
    (A.continuous.mul hcont).integrable_of_hasCompactSupport (hs.mul_left (f := A))
  have hj := (hcont.integrable_of_hasCompactSupport hs (μ := volume)).const_mul ‖V - W‖
  have h := integral_mono (hi V) ((hi W).add hj) (by
    intro x
    change V x * u x ^ 2 ≤ W x * u x ^ 2 + ‖V - W‖ * u x ^ 2
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hx : V x - W x ≤ ‖V - W‖ :=
      (le_abs_self _).trans ((V - W).norm_coe_le_norm x)
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add (hi W) hj, integral_const_mul, hn, mul_one] at h
  unfold energy
  linarith

private theorem lower (V : Space n →ᵇ ℝ) : BddBelow (energy V '' tests n) := by
  refine ⟨-‖V‖, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h := compareEnergy 0 V hu
  rw [zero_sub, norm_neg] at h
  have hn : 0 ≤ energy 0 u := by
    unfold energy
    apply add_nonneg _ (integral_nonneg (fun x => mul_nonneg (le_refl (0 : ℝ)) (sq_nonneg _)))
    exact integral_nonneg (fun x => sq_nonneg _)
  linarith

private theorem oneSide (V W : Space n →ᵇ ℝ) :
    ground n V - ground n W ≤ ‖V - W‖ := by
  rw [sub_le_comm]
  change ground n V - ‖V - W‖ ≤ sInf (energy W '' tests n)
  apply le_csInf ((existsTest n).image _)
  rintro _ ⟨u, hu, rfl⟩
  have hv : ground n V ≤ energy V u := csInf_le (lower V) (mem_image_of_mem _ hu)
  exact sub_le_iff_le_add.mpr (hv.trans (compareEnergy V W hu))

theorem OMA.solution : type_of% @OMA.S_mo_235381_c2.main := by
  intro n
  refine ⟨existsTest n, ?_⟩
  intro V W
  rw [abs_sub_le_iff]
  exact ⟨oneSide V W, by rw [norm_sub_rev V W]; exact oneSide W V⟩
