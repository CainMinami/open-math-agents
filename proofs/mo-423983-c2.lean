import OMAStatements.S_mo_423983_c2
import Mathlib

namespace MO423983c2
open Set OMA.S_mo_423983_c2
open scoped ContDiff Manifold NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma curveOn {V : E → E} {c : ℝ → E} {s : Set ℝ} (h : ∀ t ∈ s, HasDerivAt c (V (c t)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (M := E) c V s := fun t ht =>
  (hasMFDerivWithinAt_iff_hasFDerivWithinAt).2 (h t ht).hasFDerivAt.hasFDerivWithinAt

lemma section_smooth {V : E → E} (hV : ContDiff ℝ 1 V) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff.2 hV

lemma complete_of_bounded [CompleteSpace E] {V : E → E} (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) : Complete V := by
  obtain ⟨K, hK⟩ := hV.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hV.continuous
  intro p
  have key := (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo
    (I := 𝓘(ℝ, E)) (M := E) (v := V) (section_smooth hV) p).2 ?_
  · obtain ⟨c, h0, h⟩ := key
    exact ⟨c, h0, fun t => by
      have h2 : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight (V (c t))) t :=
        hasMFDerivAt_iff_hasFDerivAt.1 (h t)
      simpa using h2.hasDerivAt⟩
  intro a
  set T : ℝ := |a| with hT
  have hT0 : 0 ≤ T := abs_nonneg a
  set L : ℝ≥0 := C.toNNReal with hL
  have pl : IsPicardLindelof (fun _ => V) (tmin := -T) (tmax := T) ⟨0, by constructor <;> linarith⟩
      p (L * T.toNNReal) 0 L K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => (hC x).trans (Real.le_coe_toNNReal C)
      mul_max_le := by simp [Real.coe_toNNReal _ hT0] }
  obtain ⟨c, h0, h⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨c, h0, curveOn fun t ht => ?_⟩
  have h1 : -T < t := by have := neg_abs_le a; have := le_abs_self a; rw [hT]; linarith [ht.1]
  have h2 : t < T := by have := le_abs_self a; linarith [ht.2]
  exact (h t ⟨h1.le, h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)

/-- A solution on `(-1,1)` which blows up like `k/(1-t)^n` at `1` excludes a global one. -/
lemma not_complete {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V) (g : ℝ → ℝ × ℝ) (k : ℝ) (n : ℕ)
    (hn : n ≠ 0) (hk : k ≠ 0)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (V (g t)) t)
    (hb : ∀ t ∈ Ioo (-1 : ℝ) 1, (1 - t) ^ n * (g t).1 = k) : ¬ Complete V := by
  intro h
  obtain ⟨c, h0, hc⟩ := h (g 0)
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (v := V) (t₀ := 0) (a := -1) (b := 1) (by norm_num)
    (section_smooth hV) (curveOn fun t _ => hc t) (curveOn hg) h0
  have cc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have l1 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ n * (c t).1) (𝓝[<] 1)
      (𝓝 ((1 - 1) ^ n * (c 1).1)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have l2 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ n * (c t).1) (𝓝[<] 1) (𝓝 k) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with t ht
    rw [he ht, hb t ht]
  have := tendsto_nhds_unique l1 l2
  rw [sub_self, zero_pow hn, zero_mul] at this
  exact hk this.symm

def V0 : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, 0)
def W0 : ℝ × ℝ → ℝ × ℝ := fun p => (0, p.1 ^ 2)

lemma bracket : VectorField.lieBracket ℝ V0 W0 = fun p => (-p.1 ^ 2, 2 * p.1 * p.2) := by
  funext p
  have h1 : HasFDerivAt V0 ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) p :=
    (hasFDerivAt_snd).prodMk (hasFDerivAt_const _ _)
  have h2 : HasFDerivAt W0 ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    refine (hasFDerivAt_const _ _).prodMk ?_
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
  rw [VectorField.lieBracket, h1.fderiv, h2.fderiv]
  simp [V0, W0]

end MO423983c2

open Set OMA.S_mo_423983_c2 MO423983c2 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_423983_c2.main := by
  refine ⟨⟨V0, W0, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold V0; fun_prop
  · unfold W0; fun_prop
  · intro p
    refine ⟨fun t => (p.1 + t * p.2, p.2), by simp, fun t => ?_⟩
    have := ((hasDerivAt_id t).mul_const p.2).const_add p.1
    simpa [V0] using this.prodMk (hasDerivAt_const t p.2)
  · intro p
    refine ⟨fun t => (p.1, p.2 + t * p.1 ^ 2), by simp, fun t => ?_⟩
    have := ((hasDerivAt_id t).mul_const (p.1 ^ 2)).const_add p.2
    simpa [W0] using (hasDerivAt_const t p.1).prodMk this
  · refine not_complete (k := 6) (n := 2) ((show ContDiff ℝ 1 V0 by unfold V0; fun_prop).add
      (show ContDiff ℝ 1 W0 by unfold W0; fun_prop))
      (fun t => (6 * ((1 - t) ^ 2)⁻¹, 12 * ((1 - t) ^ 3)⁻¹)) two_ne_zero (by norm_num) ?_ ?_
    · intro t ht
      have h0 : (1 - t) ≠ 0 := by have := ht.2; intro h; linarith
      have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h1 := ((hd.pow 2).inv (pow_ne_zero 2 h0)).const_mul 6
      have h2 := ((hd.pow 3).inv (pow_ne_zero 3 h0)).const_mul 12
      refine (h1.prodMk h2).congr_deriv ?_
      ext <;> simp [V0, W0] <;> field_simp <;> ring
    · intro t ht
      have h0 : (1 - t) ≠ 0 := by have := ht.2; intro h; linarith
      simp only; field_simp
  · rw [bracket]
    refine not_complete (k := -1) (n := 1) (by fun_prop)
      (fun t => (-(1 - t)⁻¹, 0)) one_ne_zero (by norm_num) ?_ ?_
    · intro t ht
      have h0 : (1 - t) ≠ 0 := by have := ht.2; intro h; linarith
      have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      refine ((hd.inv h0).neg.prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
      ext <;> simp
    · intro t ht
      have h0 : (1 - t) ≠ 0 := by have := ht.2; intro h; linarith
      simp only; field_simp
  · intro E _ _ _ V W hV cV hW cW
    have hS : ContDiff ℝ ∞ (V + W) := hV.add hW
    have cS : HasCompactSupport (V + W) := cV.add cW
    have hB : ContDiff ℝ ∞ (VectorField.lieBracket ℝ V W) :=
      hV.lieBracket_vectorField hW (by simp)
    have cB : HasCompactSupport (VectorField.lieBracket ℝ V W) := by
      refine cV.mono' fun x hx => ?_
      by_contra h
      refine hx ?_
      have h1 : V x = 0 := image_eq_zero_of_notMem_tsupport h
      have h2 : fderiv ℝ V x = 0 := image_eq_zero_of_notMem_tsupport
        fun h' => h (tsupport_fderiv_subset ℝ h')
      simp [VectorField.lieBracket, h1, h2]
    exact ⟨complete_of_bounded (hV.of_le (by simp)) cV,
      ⟨hS, cS, complete_of_bounded (hS.of_le (by simp)) cS⟩,
      ⟨hB, cB, complete_of_bounded (hB.of_le (by simp)) cB⟩⟩
