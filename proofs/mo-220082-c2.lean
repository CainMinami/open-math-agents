import OMAStatements.S_mo_220082_c2

open OMA.S_mo_220082_c2
open scoped Topology

noncomputable section

namespace SphereRellich

/-- 投影到有限个 Fourier 模式。 -/
private def truncateModes (s : Finset Mode) : Coeffs →L[ℂ] Coeffs :=
  ∑ n ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : Mode => ℂ) 2 n) ∘L
    (lp.evalCLM ℂ (fun _ : Mode => ℂ) 2 n)

private theorem truncate_apply (s : Finset Mode) (u : Coeffs) (n : Mode) :
    truncateModes s u n = if n ∈ s then u n else 0 := by
  unfold truncateModes
  rw [sum_apply]
  change (∑ m ∈ s, lp.single (E := fun _ : Mode => ℂ) 2 m (u m)) n = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]

private theorem compact_truncate (s : Finset Mode) : IsCompactOperator (truncateModes s) := by
  change truncateModes s ∈ compactOperator (RingHom.id ℂ) Coeffs Coeffs
  unfold truncateModes
  apply Submodule.sum_mem
  intro n _
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (lp.evalCLM ℂ (fun _ : Mode => ℂ) 2 n)).continuous_comp
    (lp.singleContinuousLinearMap ℂ (fun _ : Mode => ℂ) 2 n).continuous

private theorem high_mode {n : Mode} {δ : ℝ} (hδ : 0 < δ)
    (hn : n ∉ Metric.closedBall (0 : Mode) δ⁻¹) :
    1 ≤ δ * (‖n 0‖ + ‖n 1‖) := by
  rw [← div_le_iff₀' hδ, one_div]
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hn
  refine hn.le.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro j
  fin_cases j
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- 在截断范围以外，两偏导的 Fourier 系数控制原系数。 -/
private theorem tail_bound (u : Coeffs) (d : Fin 2 → Coeffs)
    (hd : ∀ (j : Fin 2) (n : Mode), d j n = (n j : ℂ) * u n)
    {δ : ℝ} (hδ : 0 < δ) (s : Finset Mode)
    (hs : ∀ n ∉ s, n ∉ Metric.closedBall (0 : Mode) δ⁻¹) :
    ‖u - truncateModes s u‖ ≤ δ * (‖d 0‖ + ‖d 1‖) := by
  calc
    _ ≤ ‖δ • (lp.toNorm (d 0) + lp.toNorm (d 1))‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      rw [lp.coeFn_sub, Pi.sub_apply, truncate_apply]
      split
      · rw [sub_self, norm_zero]; exact norm_nonneg _
      next hn =>
        rw [sub_zero]
        change ‖u n‖ ≤ ‖δ * (‖d 0 n‖ + ‖d 1 n‖)‖
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hd, hd, norm_mul, norm_mul,
          Complex.norm_intCast, Complex.norm_intCast, ← Int.norm_eq_abs, ← Int.norm_eq_abs,
          ← add_mul, ← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) (high_mode hδ (hs n hn))
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      simpa only [lp.norm_toNorm] using norm_add_le (lp.toNorm (d 0)) (lp.toNorm (d 1))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- 两个弱导数都在 L² 中且依赖于输入连续，故截断在单位球上一致收敛。 -/
private theorem compact_fourier (f : E →L[ℂ] Coeffs) (d : Fin 2 → E →L[ℂ] Coeffs)
    (hd : ∀ x (j : Fin 2) (n : Mode), d j x n = (n j : ℂ) * f x n) :
    IsCompactOperator f := by
  change f ∈ {g : E →L[ℂ] Coeffs | IsCompactOperator g}
  apply closure_minimal (Set.Subset.refl _) isClosed_setOfPred_isCompactOperator
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M := ‖d 0‖ + ‖d 1‖
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := ε / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let b := (isCompact_closedBall (0 : Mode) δ⁻¹).finite_of_discrete
  let s := b.toFinset
  have hs : ∀ n ∉ s, n ∉ Metric.closedBall (0 : Mode) δ⁻¹ := by
    intro n hn h
    exact hn (b.mem_toFinset.mpr h)
  refine ⟨(truncateModes s) ∘L f, (compact_truncate s).comp_clm f, ?_⟩
  rw [dist_eq_norm]
  have hlt : δ * M < ε := by
    calc
      _ < δ * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ ε (by positivity : M + 1 ≠ 0)
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_) hlt
  intro x
  refine (tail_bound (f x) (fun j => d j x) (hd x) hδ s hs).trans ?_
  unfold M
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ((d 0).le_opNorm x) ((d 1).le_opNorm x)) hδ.le

private theorem weak_deriv (x : ↥spinH1) (k : Patch) (j : Fin 2) (n : Mode) :
    fourier (ordinaryPart k j x.val) n = (n j : ℂ) * fourier (localValue k x.val) n := by
  have hx := x.property
  simp only [spinH1, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  exact sub_eq_zero.mp (hx k j n)

theorem injective_inclusion : Function.Injective inclusion := by
  intro x y h
  have hv (k : Patch) : localValue k x.val = localValue k y.val :=
    congrArg (fun u : ↥spinL2 => u.val k) h
  apply Subtype.ext
  refine Prod.ext h ?_
  funext j
  apply PiLp.ext
  intro k
  have he : ordinaryPart k j x.val = ordinaryPart k j y.val := by
    apply fourier.injective
    apply lp.ext
    funext n
    rw [weak_deriv, weak_deriv, hv]
  change x.val.2 j k - connection k.2 j (localValue k x.val) =
    y.val.2 j k - connection k.2 j (localValue k y.val) at he
  rw [hv] at he
  exact sub_left_inj.mp he

/-- 联络是有界的零阶项，减去它后即得到平面上的弱导数。 -/
private theorem compact_local (k : Patch) :
    IsCompactOperator ((localValue k) ∘L spinH1.subtypeL) := by
  let F := fourier.toContinuousLinearEquiv.toContinuousLinearMap
  have h := @compact_fourier (↥spinH1) inferInstance (inferInstanceAs (NormedSpace ℂ (↥spinH1)))
    (F ∘L (localValue k) ∘L spinH1.subtypeL)
    (fun j => F ∘L (ordinaryPart k j) ∘L spinH1.subtypeL) (fun x => weak_deriv x k)
  have hc := h.continuous_comp fourier.symm.continuous
  have he : fourier.symm ∘ (F ∘L (localValue k) ∘L spinH1.subtypeL) =
      ⇑((localValue k) ∘L spinH1.subtypeL) := by
    funext x
    exact fourier.symm_apply_apply _
  rw [he] at hc
  exact hc

/-- 两张图及两种手征分量只有有限个，逐分量取得的紧集可直接相乘。 -/
private theorem compact_sections :
    IsCompactOperator (spinL2.subtypeL ∘L inclusion) := by
  have h (k : Patch) : ∃ K : Set LocalL2, IsCompact K ∧
      ∀ᶠ x : ↥spinH1 in 𝓝 0, localValue k x.val ∈ K := compact_local k
  choose K hK hsub using h
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Patch => LocalL2)
  refine ⟨_, (isCompact_pi_infinite hK).image e.symm.continuous, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hsub] with x hx
  exact ⟨e (inclusion x).val, hx, e.symm_apply_apply _⟩

theorem compact_inclusion : IsCompactOperator inclusion := by
  have hclosed : IsClosed (spinL2 : Set Sections) :=
    Submodule.isClosed_topologicalClosure _
  exact compact_sections.codRestrict (V := spinL2) (fun x => (inclusion x).property) hclosed

end SphereRellich

theorem OMA.solution : type_of% @OMA.S_mo_220082_c2.main :=
  ⟨SphereRellich.injective_inclusion, SphereRellich.compact_inclusion⟩

end
