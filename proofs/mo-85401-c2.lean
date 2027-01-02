import OMAStatements.S_mo_85401_c2

namespace OMA.S_mo_85401_c2

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

private theorem norm_sq_test {d : ℕ} {F : Type} [NormedAddCommGroup F]
    {f : E d → F} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, toReal_eLpNorm hf.1,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.1]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

private theorem poincare_iff {d : ℕ} (Ω : Set (E d)) :
    Poincare Ω ↔ ∃ C : ℝ, 0 < C ∧ ∀ u, Test Ω u →
      (∫ x, u x ^ 2) ≤ C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun u hu => ?_⟩
    have hf : MemLp u 2 volume :=
      hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
    have hD : MemLp (fderiv ℝ u) 2 volume :=
      (hu.1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hu.2.1.fderiv ℝ)
    have hz := h (hf.toLp u, hD.toLp (fderiv ℝ u))
      (subset_closure ⟨u, hu, hf, hD, rfl⟩)
    simpa only [norm_sq_test, Real.norm_eq_abs, sq_abs] using hz
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    change H10 Ω ⊆ {z : GraphSpace d | ‖z.1‖ ^ 2 ≤ C * ‖z.2‖ ^ 2}
    unfold H10
    refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop))
    rintro z ⟨u, hu, hf, hD, rfl⟩
    change ‖hf.toLp u‖ ^ 2 ≤ C * ‖hD.toLp (fderiv ℝ u)‖ ^ 2
    simpa only [norm_sq_test, Real.norm_eq_abs, sq_abs] using h u hu

open scoped ContDiff in
private theorem cutoff : ∃ (φ : ℝ → ℝ) (B : ℝ), 0 < B ∧ ContDiff ℝ ∞ φ ∧
    (∀ s, |s| < 1 → φ s = 0) ∧ (∀ s, 2 ≤ |s| → φ s = 1) ∧
    (∀ s, ‖fderiv ℝ φ s‖ ≤ B) ∧
    (∀ s, |s| ≥ 2 ∨ |s| ≤ 1 → fderiv ℝ φ s = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hi : ∀ s : ℝ, |s| ≤ 1 → (⇑b) =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    intro s hs
    apply b.eventuallyEq_one_of_mem_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact lt_of_le_of_lt hs (by change (1 : ℝ) < 5 / 4; norm_num)
  have ho : ∀ s : ℝ, 2 ≤ |s| → s ∉ tsupport b := by
    intro s hs
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    exact lt_of_lt_of_le (by change (7 : ℝ) / 4 < 2; norm_num) hs
  refine ⟨fun s => 1 - b s, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    contDiff_const.sub hb, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact sub_eq_zero.mpr (hi s hs.le).eq_of_nhds.symm
  · intro s hs
    change 1 - b s = 1
    rw [image_eq_zero_of_notMem_tsupport (ho s hs), sub_zero]
  · intro s
    rw [fderiv_const_sub, norm_neg]
    exact (hC s).trans (le_max_right _ _)
  · intro s hs
    rw [fderiv_const_sub, neg_eq_zero]
    rcases hs with hs | hs
    · exact fderiv_of_notMem_tsupport ℝ (ho s hs)
    · rw [(hi s hs).fderiv_eq, fderiv_const_apply]

variable {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}

private theorem sqInt (hu : Test Ω u) : Integrable (fun x => u x ^ 2) :=
  (hu.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hu.2.1).integrable_sq

private theorem gradInt (hu : Test Ω u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
  ((hu.1.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (p := 2)
    (μ := volume) (hu.2.1.fderiv ℝ).norm).integrable_sq

private theorem indInt {K : Set (E d)} (hK : IsCompact K) (a : ℝ) :
    Integrable (K.indicator (fun _ => a)) :=
  (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)

private theorem necessary (h : Poincare Ω) : CapacityBound Ω := by
  obtain ⟨C, hC, h⟩ := (poincare_iff Ω).mp h
  refine ⟨C, hC, fun K hK _ => ?_⟩
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hvK => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hC, mul_comm]
  refine le_trans ?_ (h v hv)
  have hi : (∫ x, K.indicator (fun _ => (1 : ℝ)) x) = volume.real K :=
    integral_indicator_one hK.measurableSet
  rw [← hi]
  refine integral_mono (indInt hK 1) (sqInt hv) fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact one_le_pow₀ (hvK x hx)
  · rw [indicator_of_notMem hx]
    exact sq_nonneg _

private def level (u : E d → ℝ) (t : ℝ) := {x | t ≤ |u x|}

private theorem levelMeas (hu : Test Ω u) (t : ℝ) : MeasurableSet (level u t) :=
  (isClosed_le continuous_const hu.1.continuous.abs).measurableSet

private theorem levelSub (u : E d → ℝ) {t : ℝ} (ht : 0 < t) :
    level u t ⊆ tsupport u := by
  intro x hx
  exact subset_tsupport u (abs_pos.mp (ht.trans_le hx))

private theorem levelCompact (hu : Test Ω u) {t : ℝ} (ht : 0 < t) :
    IsCompact (level u t) :=
  IsCompact.of_isClosed_subset hu.2.1 (isClosed_le continuous_const hu.1.continuous.abs)
    (levelSub u ht)

private noncomputable def tailInt (u f : E d → ℝ) (t : ℝ) :=
  ∫ x, (level u t).indicator f x

private noncomputable def energy (u : E d → ℝ) (x : E d) :=
  ‖fderiv ℝ u x‖ ^ 2

private noncomputable def mass (u : E d → ℝ) (x : E d) := u x ^ 2

/-- Split the mass at height s, bounding its lower portion by s² per point. -/
private theorem splitMass (hu : Test Ω u) (s : ℝ)
    {K : Set (E d)} (hK : IsCompact K) :
    (∫ x, K.indicator (mass u) x) ≤ s^2 * volume.real K + tailInt u (mass u) s := by
  have hi : (∫ x, K.indicator (fun _ => s^2) x) = s^2 * volume.real K := by
    rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  have hm : Integrable (mass u) := sqInt hu
  have hs := hm.indicator (levelMeas hu s)
  unfold tailInt
  rw [← hi, ← integral_add (indInt hK (s^2)) hs]
  refine integral_mono (hm.indicator hK.measurableSet) ((indInt hK _).add hs) fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    by_cases hy : x ∈ level u s
    · rw [indicator_of_mem hy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [indicator_of_notMem hy, add_zero]
      change u x ^ 2 ≤ s ^ 2
      rw [← sq_abs (u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hy) 2
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_add]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) x

set_option maxHeartbeats 600000 in
/-- A smooth truncation equal to one on the upper level set. Its gradient
only uses energy from the single band between t and 2t. -/
private theorem truncations :
    ∃ B : ℝ, 0 < B ∧ ∀ {d : ℕ} {Ω : Set (E d)} {u : E d → ℝ}, Test Ω u →
      ∀ t : ℝ, 0 < t → ∃ v, Test Ω v ∧ (∀ x ∈ level u (2*t), 1 ≤ v x) ∧
        (∫ x, energy v x) ≤ (B/t)^2 *
          (tailInt u (energy u) t - tailInt u (energy u) (2*t)) := by
  obtain ⟨φ, B, hB, hφ, hzero, hone, hb, hout⟩ := cutoff
  refine ⟨B, hB, ?_⟩
  intro d Ω u hu t ht
  let w := fun x => t⁻¹ * u x
  let v := φ ∘ w
  have hsc (x : E d) : |w x| = |u x| / t := by
    dsimp [w]
    rw [abs_mul, abs_inv, abs_of_pos ht, div_eq_inv_mul]
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hu.1
  have h0 : (fun s : ℝ => φ (t⁻¹ * s)) 0 = 0 := by
    simp [hzero 0 (by norm_num)]
  have hv : Test Ω v := by
    refine ⟨hφ.comp hw, ?_, ?_⟩
    · change HasCompactSupport ((fun s : ℝ => φ (t⁻¹ * s)) ∘ u)
      exact hu.2.1.comp_left (g := fun s : ℝ => φ (t⁻¹ * s)) h0
    · exact (tsupport_comp_subset (g := fun s : ℝ => φ (t⁻¹ * s)) h0 u).trans hu.2.2
  refine ⟨v, hv, ?_, ?_⟩
  · intro x hx
    exact (hone (w x) (by rw [hsc, le_div_iff₀ ht]; exact hx)).ge
  have h1 : Integrable ((level u t).indicator (energy u)) :=
    (gradInt hu).indicator (levelMeas hu t)
  have h2 : Integrable ((level u (2*t)).indicator (energy u)) :=
    (gradInt hu).indicator (levelMeas hu (2*t))
  unfold tailInt
  rw [← integral_sub h1 h2, ← integral_const_mul]
  have hvi : Integrable (energy v) := gradInt hv
  refine integral_mono hvi ((h1.sub h2).const_mul ((B/t)^2)) fun x => ?_
  have he : energy v x =
      ‖(fderiv ℝ φ (w x)).comp (t⁻¹ • fderiv ℝ u x)‖ ^ 2 := by
    unfold energy v
    rw [fderiv_comp x (hφ.differentiable (by simp) _) (hw.differentiable (by simp) _)]
    rw [show fderiv ℝ w x = t⁻¹ • fderiv ℝ u x from
      fderiv_const_mul (hu.1.differentiable (by simp) x) _]
  change energy v x ≤ (B/t)^2 *
    ((level u t).indicator (energy u) x - (level u (2*t)).indicator (energy u) x)
  rw [he]
  by_cases hxt : t ≤ |u x|
  · rw [indicator_of_mem (show x ∈ level u t from hxt)]
    by_cases hx2 : 2*t ≤ |u x|
    · rw [indicator_of_mem (show x ∈ level u (2*t) from hx2),
        hout (w x) (Or.inl (by rw [hsc]; exact (le_div_iff₀ ht).mpr hx2))]
      simp
    · rw [indicator_of_notMem (show x ∉ level u (2*t) from hx2), sub_zero]
      unfold energy
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  · have hxt' := lt_of_not_ge hxt
    rw [indicator_of_notMem (show x ∉ level u t from hxt),
      indicator_of_notMem (show x ∉ level u (2*t) from not_le.mpr (by linarith : |u x| < 2*t)),
      hout (w x) (Or.inr (by rw [hsc, div_le_iff₀ ht, one_mul]; exact hxt'.le))]
    simp

/-- Capacity controls a whole level set by the energy of the preceding band. -/
private theorem band (h : CapacityBound Ω) :
    ∃ D : ℝ, 0 < D ∧ ∀ u, Test Ω u → ∀ t : ℝ, 0 < t →
      (2*(2*t))^2 * volume.real (level u (2*t)) ≤
        D * (tailInt u (energy u) t - tailInt u (energy u) (2*t)) := by
  obtain ⟨C, hC, hcap⟩ := h
  obtain ⟨B, hB, htr⟩ := truncations
  refine ⟨16*C*B^2, by positivity, ?_⟩
  intro u hu t ht
  obtain ⟨v, hv, hvK, he⟩ := htr hu t ht
  have ht2 : 0 < 2*t := by positivity
  have hk := hcap _ (levelCompact hu ht2) ((levelSub u ht2).trans hu.2.2)
  have hc : capacity Ω (level u (2*t)) ≤ ENNReal.ofReal (∫ x, energy v x) :=
    iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hvK le_rfl))
  have hp : 0 ≤ ∫ x, energy v x := integral_nonneg (fun _ => sq_nonneg _)
  have hvol := (div_le_iff₀ hC).mp (((ENNReal.ofReal_le_ofReal_iff hp).mp (hk.trans hc)).trans he)
  refine (mul_le_mul_of_nonneg_left hvol (sq_nonneg (2 * (2*t)))).trans_eq ?_
  field_simp
  ring

private theorem sufficient (h : CapacityBound Ω) : Poincare Ω := by
  obtain ⟨D, hD, hband⟩ := band h
  refine (poincare_iff Ω).mpr ⟨D, hD, ?_⟩
  intro u hu
  obtain ⟨M, hM⟩ := hu.2.1.exists_bound_of_continuous hu.1.continuous
  have hg : Integrable (energy u) := gradInt hu
  -- Sum the bands by downward induction from a height above the maximum.
  have aux (n : ℕ) (t : ℝ) (ht : 0 < t) (hmax : M < 2^n*t) :
      tailInt u (mass u) (2*t) ≤ D * tailInt u (energy u) t := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero, one_mul] at hmax
      have hempty (s : ℝ) (hs : t ≤ s) : level u s = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x
        have hb := hM x
        rw [Real.norm_eq_abs] at hb
        exact not_le.mpr ((hb.trans_lt hmax).trans_le hs)
      simp [tailInt, hempty t le_rfl, hempty (2*t) (by linarith)]
    | succ n ih =>
      have ht2 : 0 < 2*t := by positivity
      rw [pow_succ, mul_assoc] at hmax
      have hi := ih (2*t) ht2 hmax
      have hsplit := splitMass hu (2*(2*t)) (levelCompact hu ht2)
      exact hsplit.trans ((add_le_add (hband u hu t ht) hi).trans_eq (by ring))
  have bound (t : ℝ) (ht : 0 < t) :
      tailInt u (mass u) (2*t) ≤ D * ∫ x, energy u x := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M/t) (by norm_num : (1 : ℝ) < 2)
    refine (aux n t ht ((div_lt_iff₀ ht).mp hn)).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    refine integral_mono (hg.indicator (levelMeas hu t)) hg fun x => ?_
    by_cases hx : x ∈ level u t
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  -- The remaining error is taken on the compact support, even for unbounded Ω.
  have hc : IsCompact (tsupport u) := hu.2.1
  have hind : (tsupport u).indicator (mass u) = mass u := by
    ext x
    by_cases hx : x ∈ tsupport u
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp [mass, image_eq_zero_of_notMem_tsupport hx]
  let F := fun t : ℝ => (2*t)^2 * volume.real (tsupport u) + D * ∫ x, energy u x
  have hf : Tendsto F (𝓝[>] 0) (𝓝 (D * ∫ x, energy u x)) := by
    have hcont : Continuous F := by unfold F; fun_prop
    simpa [F] using hcont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs := splitMass hu (2*t) hc
  rw [hind] at hs
  exact hs.trans (add_le_add le_rfl (bound t ht))

end OMA.S_mo_85401_c2

open OMA.S_mo_85401_c2

theorem OMA.solution : type_of% @OMA.S_mo_85401_c2.main := by
  intro d Ω _
  exact ⟨necessary, sufficient⟩
