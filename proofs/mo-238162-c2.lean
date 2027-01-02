import OMAStatements.S_mo_238162_c2
open MeasureTheory Filter OMA.S_mo_238162_c2
open scoped FourierTransform Topology

namespace Solver238162
noncomputable section

private theorem multiplier (a : ℝ → ℂ) (ha : Measurable a) (hb : ∀ x, ‖a x‖ ≤ 1) :
    ∃ M : Op, (∀ f : L2, ∀ᵐ x : ℝ, M f x = a x * f x) ∧ ∀ f, ‖M f‖ ≤ ‖f‖ := by
  have bound (f : L2) (x : ℝ) : ‖a x * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have hm (f : L2) : MemLp (fun x => a x * f x) 2 volume :=
    (Lp.memLp f).mono (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall (bound f))
  let m (f : L2) := (hm f).toLp _
  have he (f : L2) : ∀ᵐ x : ℝ, m f x = a x * f x := (hm f).coeFn_toLp
  have hn (f : L2) : ‖m f‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he f] with x hx
    rw [hx]
    exact bound f x
  let L : L2 →ₗ[ℂ] L2 := {
    toFun := m
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [he (f + g), he f, he g, Lp.coeFn_add f g,
        Lp.coeFn_add (m f) (m g)] with x h h₁ h₂ h₃ h₄
      simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]
    map_smul' := by
      intro c f
      change m (c • f) = c • m f
      apply Lp.ext
      filter_upwards [he (c • f), he f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c (m f)] with x h h₁ h₂ h₃
      simp only [h, h₂, h₃, Pi.smul_apply, h₁, smul_eq_mul, mul_left_comm] }
  exact ⟨L.mkContinuous 1 (fun f => by rw [one_mul]; exact hn f), he, hn⟩

private theorem averages (B : Op) (hb : ∀ f, ‖B f‖ ≤ ‖f‖) :
    ∃ D : Op, (∀ u, ‖D u‖ ≤ ‖u‖) ∧ (∀ u, B (D u) = 0) ∧
      (∀ f, B f = 0 → D f = f) ∧
      ∀ u, Tendsto (birkhoffAverage ℂ (step B) id · u) atTop (𝓝 (D u)) := by
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact hb x
  have hA : ‖ContinuousLinearMap.adjoint B‖ ≤ 1 := by simpa using hB
  have hn : ‖step B‖ ≤ 1 := by
    refine (step B).opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul]
    change ‖x - ContinuousLinearMap.adjoint B (B x)‖ ≤ ‖x‖
    have h := (ContinuousLinearMap.adjoint B).le_of_opNorm_le hA (B x)
    rw [one_mul] at h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint B (B x))]
  let K := (step B).eqLocus (1 : Op)
  have hk (x : L2) : x ∈ K ↔ B x = 0 := by
    change x - ContinuousLinearMap.adjoint B (B x) = x ↔ _
    rw [sub_eq_self]
    change x ∈ ((ContinuousLinearMap.adjoint B).comp B).ker ↔ x ∈ B.ker
    rw [ContinuousLinearMap.ker_adjoint_comp_self]
  exact ⟨K.starProjection, K.norm_starProjection_apply_le,
    fun u => (hk _).mp (K.starProjection_apply_mem u),
    fun f hf => Submodule.starProjection_eq_self_iff.mpr ((hk f).mpr hf),
    (step B).tendsto_birkhoffAverage_orthogonalProjection hn⟩

private theorem hilbert :
    ∃ H : Op, (∀ f : L2, ∀ᵐ ξ : ℝ, (𝓕 (H f) : L2) ξ = symbol ξ * (𝓕 f : L2) ξ) ∧
      ∀ f, ‖H f‖ ≤ ‖f‖ := by
  obtain ⟨M, hm, hn⟩ := multiplier symbol (by unfold symbol; exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
    (by intro x; unfold symbol; split <;> simp)
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  refine ⟨F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (M.comp F.toContinuousLinearEquiv.toContinuousLinearMap), ?_, ?_⟩
  · intro f
    change ∀ᵐ ξ : ℝ, F (F.symm (M (F f))) ξ = symbol ξ * F f ξ
    rw [F.apply_symm_apply]
    exact hm _
  · intro f
    change ‖F.symm (M (F f))‖ ≤ ‖f‖
    rw [F.symm.norm_map]
    exact (hn _).trans_eq (F.norm_map _)

private theorem residual (R : ℝ → ℂ) (hr : Measurable R) (H : Op)
    (hn : ∀ f, ‖H f‖ ≤ ‖f‖) :
    ∃ B : Op, (∀ f, ‖B f‖ ≤ ‖f‖) ∧
      (∀ f : L2, ∀ᵐ x : ℝ, B f x =
        (H f x - R x * f x) / (2 * (1 + (‖R x‖ : ℂ)))) ∧
      ∀ f : L2, B f = 0 ↔ ∀ᵐ x : ℝ, H f x = R x * f x := by
  let a (x : ℝ) : ℂ := (1 + (‖R x‖ : ℂ))⁻¹
  have ha : Measurable a := by unfold a; fun_prop
  have na (x : ℝ) : ‖a x‖ = (1 + ‖R x‖)⁻¹ := by
    unfold a
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨M, hm, nm⟩ := multiplier a ha (fun x => by
    rw [na]; exact inv_le_one_of_one_le₀ (by simp))
  obtain ⟨N, hg, ng⟩ := multiplier (fun x => a x * R x) (ha.mul hr) (fun x => by
    rw [norm_mul, na, inv_mul_le_iff₀ (by positivity)]
    simp)
  let B : Op := (2 : ℂ)⁻¹ • (M.comp H - N)
  have he (f : L2) : ∀ᵐ x : ℝ, B f x =
      (H f x - R x * f x) / (2 * (1 + (‖R x‖ : ℂ))) := by
    change ∀ᵐ x : ℝ, ((2 : ℂ)⁻¹ • (M (H f) - N f) : L2) x = _
    filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (M (H f) - N f),
      Lp.coeFn_sub (M (H f)) (N f), hm (H f), hg f] with x h₁ h₂ h₃ h₄
    simp only [h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.sub_apply, h₃, h₄, a,
      div_eq_mul_inv, mul_inv_rev]
    ring
  refine ⟨B, ?_, he, ?_⟩
  · intro f
    change ‖(2 : ℂ)⁻¹ • (M (H f) - N f)‖ ≤ ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    linarith [norm_sub_le (M (H f)) (N f), nm (H f), hn f, ng f]
  · intro f
    constructor
    · intro hf
      have h := he f
      rw [hf] at h
      filter_upwards [h, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hz
      have hp : 1 + (‖R x‖ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add]
        exact_mod_cast (show (1 + ‖R x‖) ≠ 0 by positivity)
      rw [hz, Pi.zero_apply, eq_comm, div_eq_zero_iff] at hx
      exact sub_eq_zero.mp (hx.resolve_right (mul_ne_zero two_ne_zero hp))
    · intro hf
      apply Lp.ext
      filter_upwards [he f, hf] with x hx hy
      simp [hx, hy]

/- The exterior cutoff C satisfies ‖C D‖ ≤ 1/2 for the solution projection D.
   Inverting I - C D gives a preimage supported inside the interval. -/
private theorem localize (R : ℝ → ℂ) (r : ℝ) (hr : ∀ x : ℝ, r ≤ |x| → 2 ≤ ‖R x‖)
    (H D : Op) (hn : ∀ f, ‖H f‖ ≤ ‖f‖) (hd : ∀ u, ‖D u‖ ≤ ‖u‖)
    (hs : ∀ u : L2, ∀ᵐ x : ℝ, H (D u) x = R x * D u x)
    (hi : ∀ u, D (D u) = D u) (f : L2) (hf : D f = f) :
    ∃ u : L2, (∀ᵐ x : ℝ, r ≤ |x| → u x = 0) ∧ D u = f := by
  obtain ⟨C, hc, _⟩ := multiplier (fun x => if r ≤ |x| then 1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_id.abs)
      measurable_const measurable_const) (by intro x; split <;> simp)
  have hnorm : ‖C.comp D‖ ≤ 1 / 2 := by
    refine (C.comp D).opNorm_le_bound (by norm_num) fun u => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hn (D u)).trans (hd u))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hc (D u), hs u] with x hx hy
    rw [ContinuousLinearMap.comp_apply, hx, hy, norm_mul (R x)]
    split
    · next h =>
      rw [one_mul]
      nlinarith [mul_le_mul_of_nonneg_right (hr x h) (norm_nonneg (D u x))]
    · rw [zero_mul, norm_zero]; positivity
  let V := Units.oneSub (C.comp D) (hnorm.trans_lt (by norm_num))
  let y := (↑(V⁻¹) : Op) f
  have hy : y - C (D y) = f := by
    change ((V : Op) * (↑(V⁻¹) : Op)) f = f
    rw [Units.mul_inv]
    rfl
  refine ⟨D y - C (D y), ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (D y) (C (D y)), hc (D y)] with x hx hcx
    intro h
    simp only [hx, Pi.sub_apply, hcx, if_pos h, one_mul, sub_self]
  · rw [map_sub, hi]
    have h := congrArg D hy
    rwa [map_sub, hf] at h

end
end Solver238162

open Solver238162 in
theorem OMA.solution : type_of% @OMA.S_mo_238162_c2.main := by
  intro P Q hQ R growth
  have hr : Continuous R :=
    (P.continuous.comp Complex.continuous_ofReal).div
      (Q.continuous.comp Complex.continuous_ofReal) hQ
  obtain ⟨b, hb⟩ := growth 2
  let r := max 1 b
  have ht (x : ℝ) (hx : r ≤ |x|) : 2 ≤ ‖R x‖ := hb x ((le_max_right _ _).trans hx)
  obtain ⟨H, hH, hn⟩ := hilbert
  obtain ⟨B, nb, he, hk⟩ := residual R hr.measurable H hn
  obtain ⟨D, hd, hz, hp, hav⟩ := averages B nb
  have hs (u : L2) := (hk _).mp (hz u)
  refine ⟨H, B, r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hH, he,
    fun u => ⟨D u, hav u, hs u⟩, ?_⟩
  intro f
  constructor
  · intro hf
    obtain ⟨u, hu, huf⟩ := localize R r ht H D hn hd hs
      (fun u => hp _ (hz u)) f (hp _ ((hk f).mpr hf))
    exact ⟨u, hu, huf ▸ hav u⟩
  · rintro ⟨u, _, hu⟩
    rw [tendsto_nhds_unique hu (hav u)]
    exact hs u
