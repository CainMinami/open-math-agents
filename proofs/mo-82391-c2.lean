import OMAStatements.S_mo_82391_c2

open MeasureTheory Filter Set OMA.S_mo_82391_c2
open scoped ENNReal Topology

namespace LaplaceApprox

private theorem necessity {D : Set ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (h : Represents D p f) : ApproximationTest D p f := by
  obtain ⟨g, hg, hloc, hrep⟩ := h
  let s := SimpleFunc.approxOn g hg univ 0 (mem_univ _)
  have hs (n : ℕ) (t : ℝ) : ‖s n t - g t‖ ≤ ‖g t‖ := by
    have he := SimpleFunc.edist_approxOn_le hg (mem_univ (0 : ℝ)) t n
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at he
    simpa [s, dist_eq_norm] using he
  have ht (t : ℝ) : Tendsto (fun n => s n t) atTop (𝓝 (g t)) :=
    SimpleFunc.tendsto_approxOn hg (mem_univ _) (by simp)
  refine ⟨s, ?_, ?_⟩
  · intro K hK hD
    have hm := (hloc K hK hD).norm
    refine ⟨_, (hm.add hm).2, fun n => eLpNorm_mono (fun t => ?_)⟩
    change ‖s n t‖ ≤ ‖(‖g t‖ + ‖g t‖ : ℝ)‖
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (norm_le_norm_sub_add (s n t) (g t)).trans (add_le_add_left (hs n t) _)
  intro x hx
  obtain ⟨hi, he⟩ := hrep x hx
  let F : ℕ → ℝ → ℝ := fun n => weighted x (s n)
  let G := weighted x g
  have hG : Measurable G := by unfold G weighted; fun_prop
  have hF (n : ℕ) : Measurable (F n) := by
    have hm := (s n).measurable
    unfold F weighted
    fun_prop
  have hb (n : ℕ) (t : ℝ) : ‖F n t - G t‖ ≤ ‖G t‖ := by
    unfold F G weighted
    rw [← mul_sub, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hs n t) (norm_nonneg _)
  have hI (n : ℕ) : Integrable (F n) ray := by
    have hi' : Integrable (F n - G) ray :=
      hi.mono ((hF n).sub hG).aestronglyMeasurable (Eventually.of_forall (hb n))
    simpa only [G, sub_add_cancel] using hi'.add hi
  have hconv : Tendsto (fun n => eLpNorm (F n - G) 1 ray) atTop (𝓝 0) := by
    simp only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply]
    have hlim : ∀ᵐ t ∂ray, Tendsto (fun n => ‖F n t - G t‖ₑ) atTop (𝓝 (0 : ℝ≥0∞)) := by
      filter_upwards with t
      have hh : Tendsto (fun n => F n t) atTop (𝓝 (G t)) :=
        tendsto_const_nhds.mul (ht t)
      simpa using (hh.sub (tendsto_const_nhds (x := G t))).enorm
    simpa using tendsto_lintegral_of_dominated_convergence
      (F := fun n t => ‖F n t - G t‖ₑ) (f := fun _ => 0) (fun t => ‖G t‖ₑ)
      (fun n => ((hF n).sub hG).enorm)
      (fun n => Eventually.of_forall fun t => enorm_le_iff_norm_le.mpr (hb n t))
      hi.hasFiniteIntegral.ne hlim
  have hM (n : ℕ) := memLp_one_iff_integrable.mpr (hI n)
  refine ⟨hM, ?_, ?_⟩
  · exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hM G
      (memLp_one_iff_integrable.mpr hi)).mpr hconv).cauchySeq
  · rw [he]
    exact tendsto_integral_of_L1' G hi.1 (Eventually.of_forall hI) hconv

private theorem extractLimit (F : ℕ → ℝ → ℝ) (h : ∀ n, MemLp (F n) 1 ray)
    (hc : CauchySeq (fun n => (h n).toLp (F n))) {a : ℝ}
    (ha : Tendsto (fun n => ∫ t, F n t ∂ray) atTop (𝓝 a)) :
    ∃ G : ℝ → ℝ, Measurable G ∧ Integrable G ray ∧ a = (∫ t, G t ∂ray) ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧
        ∀ᵐ t ∂ray, Tendsto (fun n => F (u n) t) atTop (𝓝 (G t)) := by
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  have hL : Tendsto (fun n => eLpNorm (F n - ⇑G) 1 ray) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F h G (Lp.memLp G)).mp
    rwa [Lp.toLp_coeFn]
  refine ⟨G, (Lp.stronglyMeasurable G).measurable, memLp_one_iff_integrable.mp
    (Lp.memLp G), tendsto_nhds_unique ha ?_, ?_⟩
  · exact tendsto_integral_of_L1' G (Lp.memLp G).1
      (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (h n)) hL
  · exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (h n).1) (Lp.memLp G).1 hL).exists_seq_tendsto_ae

end LaplaceApprox

theorem OMA.solution : type_of% @OMA.S_mo_82391_c2.main := by
  intro D _ p _ f
  refine ⟨LaplaceApprox.necessity, ?_⟩
  rintro ⟨s, hloc, htest⟩
  obtain ⟨h1, hc1, ht1⟩ := htest 1 zero_lt_one
  obtain ⟨G, hG, _, _, u, hu, hlim⟩ := LaplaceApprox.extractLimit
    (fun n => weighted 1 (s n)) h1 hc1 ht1
  let g := fun t => G t / Real.exp (-(1 * t))
  have hg : Measurable g := by unfold g; fun_prop
  have hseq : ∀ᵐ t ∂ray, Tendsto (fun n => s (u n) t) atTop (𝓝 (g t)) := by
    filter_upwards [hlim] with t ht
    simpa [weighted, g, mul_div_cancel_left₀, Real.exp_ne_zero] using
      ht.div_const (Real.exp (-(1 * t)))
  refine ⟨g, hg, ?_, ?_⟩
  · intro K hK hD
    obtain ⟨C, hC, hbound⟩ := hloc K hK hD
    refine ⟨hg.aestronglyMeasurable, lt_of_le_of_lt ?_ hC⟩
    exact Lp.eLpNorm_le_of_ae_tendsto (f := fun n => ⇑(s (u n)))
      (Eventually.of_forall fun n => hbound (u n))
      (fun n => (s (u n)).measurable.aestronglyMeasurable) (ae_restrict_of_ae hseq)
  intro x hx
  obtain ⟨h, hc, ht⟩ := htest x hx
  obtain ⟨H, _, hi, he, v, hv, hsub⟩ := LaplaceApprox.extractLimit
    (fun n => weighted x (s (u n))) (fun n => h (u n))
    (hc.comp_tendsto hu.tendsto_atTop) (ht.comp hu.tendsto_atTop)
  have heq : H =ᵐ[ray] weighted x g := by
    filter_upwards [hsub, hseq] with t hH hs
    exact tendsto_nhds_unique hH (tendsto_const_nhds.mul (hs.comp hv.tendsto_atTop))
  exact ⟨hi.congr heq, he.trans (integral_congr_ae heq)⟩
