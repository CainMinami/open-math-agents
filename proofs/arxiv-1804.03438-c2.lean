import OMAStatements.S_arxiv_1804_03438_c2
import Mathlib

namespace GW1804

open MeasureTheory Filter Topology
open OMA.S_arxiv_1804_03438_c2

/-- upper frame bound gives the synthesis bound on finite sums -/
theorem synth {ι : Type} (v : ι → L2) (B : ℝ) (hB : 0 < B)
    (h : ∀ h : L2, Summable (fun p => ‖inner ℂ (v p) h‖ ^ 2) ∧
      ∑' p, ‖inner ℂ (v p) h‖ ^ 2 ≤ B * ‖h‖ ^ 2) (c : ι → ℂ) (t : Finset ι) :
    ‖∑ i ∈ t, c i • v i‖ ^ 2 ≤ B * ∑ i ∈ t, ‖c i‖ ^ 2 := by
  set w := ∑ i ∈ t, c i • v i with hw
  have h1 : ‖w‖ ^ 2 ≤ ∑ i ∈ t, ‖c i‖ * ‖inner ℂ (v i) w‖ := by
    have : ((‖w‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ t, (starRingEnd ℂ) (c i) * inner ℂ (v i) w := by
      have h2 : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [← h2]
      conv_lhs => rw [hw, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]
    calc ‖w‖ ^ 2 = ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by
          rw [this]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, RCLike.norm_conj]
  have h3 : (∑ i ∈ t, ‖c i‖ * ‖inner ℂ (v i) w‖) ^ 2 ≤
      (∑ i ∈ t, ‖c i‖ ^ 2) * ∑ i ∈ t, ‖inner ℂ (v i) w‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ i ∈ t, ‖inner ℂ (v i) w‖ ^ 2 ≤ B * ‖w‖ ^ 2 :=
    ((h w).1.sum_le_tsum t (fun _ _ => by positivity)).trans (h w).2
  have h5 : 0 ≤ ∑ i ∈ t, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h6 : (‖w‖ ^ 2) ^ 2 ≤ (∑ i ∈ t, ‖c i‖ ^ 2) * (B * ‖w‖ ^ 2) :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans (h3.trans (by gcongr))
  rcases (sq_nonneg ‖w‖).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ (B * ∑ i ∈ t, ‖c i‖ ^ 2) * ‖w‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this h0

theorem sum_ae (v : ℤ → L2) (c : ℤ → ℂ) (t : Finset ℤ) :
    ((∑ i ∈ t, c i • v i : L2) : ℝ → ℂ) =ᵐ[volume] fun x => ∑ i ∈ t, c i * (v i : ℝ → ℂ) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
    simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • v i) (∑ i ∈ t, c i • v i), Lp.coeFn_smul (c i) (v i), ih]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hi]; rfl

theorem norm_gabor {a b : ℝ} {g : ℝ → ℂ} {F : ℤ × ℤ → L2} (hF : IsGabor a b g F) (m n s : ℤ)
    (c : ℤ → ℂ) (t : Finset ℤ) :
    ‖∑ i ∈ t, c i • F (m, n + s * i)‖ = ‖∑ i ∈ t, c i • F (0, s * i)‖ := by
  have hmp : MeasurePreserving (fun x : ℝ => x - n * a) volume volume :=
    measurePreserving_sub_right volume _
  have h0 : ((∑ i ∈ t, c i • F (0, s * i) : L2) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ i ∈ t, c i * g (x - (s * i : ℤ) * a) := by
    have h : ∀ᵐ x, ∀ i : ℤ, (F (0, s * i) : ℝ → ℂ) x = g (x - (s * i : ℤ) * a) := by
      rw [ae_all_iff]; intro i
      filter_upwards [hF 0 (s * i)] with x hx
      rw [hx]; simp
    filter_upwards [sum_ae (fun i => F (0, s * i)) c t, h] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [h2 i]
  have h1 : ((∑ i ∈ t, c i • F (m, n + s * i) : L2) : ℝ → ℂ) =ᵐ[volume]
      fun x => Complex.exp (2 * Real.pi * Complex.I * (m * b * x : ℝ)) *
        ((∑ i ∈ t, c i • F (0, s * i) : L2) : ℝ → ℂ) (x - n * a) := by
    have h : ∀ᵐ x, ∀ i : ℤ, (F (m, n + s * i) : ℝ → ℂ) x =
        Complex.exp (2 * Real.pi * Complex.I * (m * b * x : ℝ)) * g (x - (n + s * i : ℤ) * a) := by
      rw [ae_all_iff]; intro i; exact hF m (n + s * i)
    filter_upwards [sum_ae (fun i => F (m, n + s * i)) c t, h,
      hmp.quasiMeasurePreserving.ae h0] with x h1 h2 h3
    rw [h1, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2 i]
    have : x - ((n + s * i : ℤ) : ℝ) * a = x - n * a - ((s * i : ℤ) : ℝ) * a := by push_cast; ring
    rw [this]; ring
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1]
  congr 1
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp]
  refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Function.comp]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((m * b * x : ℝ) : ℂ) =
      ((2 * Real.pi * (m * b * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem scale_norm {r : ℝ} (hr : 0 < r) (u : ℝ) (G : ℝ → ℂ) (hGm : AEStronglyMeasurable G volume) :
    eLpNorm (fun x => ((Real.sqrt r : ℝ) : ℂ) • G (r * x - u)) 2 volume = eLpNorm G 2 volume := by
  have hmp : MeasurePreserving (fun x : ℝ => x - u) volume volume :=
    measurePreserving_sub_right volume _
  have hmap : Measure.map (fun x : ℝ => r * x) volume = ENNReal.ofReal (r⁻¹) • volume := by
    have := Real.map_volume_mul_left hr.ne'
    rwa [abs_of_pos (inv_pos.2 hr)] at this
  have hG2 : AEStronglyMeasurable (G ∘ fun x => x - u) volume :=
    hGm.comp_measurePreserving hmp
  have h2 : eLpNorm ((G ∘ fun x => x - u) ∘ fun x => r * x) 2 volume =
      ENNReal.ofReal (r⁻¹) ^ (1 / 2 : ℝ) * eLpNorm G 2 volume := by
    rw [← eLpNorm_map_measure (by rw [hmap]; exact hG2.mono_ac Measure.smul_absolutelyContinuous)
      (by fun_prop), hmap, eLpNorm_smul_measure_of_ne_top (by norm_num),
      eLpNorm_comp_measurePreserving hGm hmp]
    simp
  have h3 : eLpNorm (fun x => ((Real.sqrt r : ℝ) : ℂ) • G (r * x - u)) 2 volume =
      ‖((Real.sqrt r : ℝ) : ℂ)‖ₑ * eLpNorm ((G ∘ fun x => x - u) ∘ fun x => r * x) 2 volume :=
    eLpNorm_const_smul ((Real.sqrt r : ℝ) : ℂ) (fun x => G (r * x - u)) 2 volume
  rw [h3, h2, ← mul_assoc]
  have h4 : ‖((Real.sqrt r : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (r⁻¹) ^ (1 / 2 : ℝ) = 1 := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 hr), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne']
    simp
  rw [h4, one_mul]

theorem norm_wavelet {a b : ℝ} (ha : 0 < a) {g : ℝ → ℂ} {F : ℤ × ℤ → L2} (hF : IsWavelet a b g F)
    (m n s : ℤ) (c : ℤ → ℂ) (t : Finset ℤ) :
    ‖∑ i ∈ t, c i • F (m, n + s * i)‖ = ‖∑ i ∈ t, c i • F (0, s * i)‖ := by
  have hr : 0 < a ^ m := zpow_pos ha m
  have hFm := hF m
  generalize a ^ m = r at hr hFm
  have hmp : MeasurePreserving (fun x : ℝ => x - n * b) volume volume :=
    measurePreserving_sub_right volume _
  have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => r * x) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left hr.ne']
    exact Measure.smul_absolutelyContinuous
  have h0 : ((∑ i ∈ t, c i • F (0, s * i) : L2) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ i ∈ t, c i * g (x - (s * i : ℤ) * b) := by
    have h : ∀ᵐ x, ∀ i : ℤ, (F (0, s * i) : ℝ → ℂ) x = g (x - (s * i : ℤ) * b) := by
      rw [ae_all_iff]; intro i
      filter_upwards [hF 0 (s * i)] with x hx
      rw [hx]; simp
    filter_upwards [sum_ae (fun i => F (0, s * i)) c t, h] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [h2 i]
  have h1 : ((∑ i ∈ t, c i • F (m, n + s * i) : L2) : ℝ → ℂ) =ᵐ[volume]
      fun x => ((Real.sqrt r : ℝ) : ℂ) •
        ((∑ i ∈ t, c i • F (0, s * i) : L2) : ℝ → ℂ) (r * x - n * b) := by
    have h : ∀ᵐ x, ∀ i : ℤ, (F (m, n + s * i) : ℝ → ℂ) x =
        ((Real.sqrt r : ℝ) : ℂ) * g (r * x - (n + s * i : ℤ) * b) := by
      rw [ae_all_iff]; intro i; exact hFm (n + s * i)
    filter_upwards [sum_ae (fun i => F (m, n + s * i)) c t, h,
      hq.ae (hmp.quasiMeasurePreserving.ae h0)] with x h1 h2 h3
    rw [h1, h3, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2 i]
    have : r * x - ((n + s * i : ℤ) : ℝ) * b = r * x - n * b - ((s * i : ℤ) : ℝ) * b := by
      push_cast; ring
    rw [this]; ring
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1,
    scale_norm hr _ _ (Lp.aestronglyMeasurable _)]

end GW1804

open GW1804 MeasureTheory Filter Topology OMA.S_arxiv_1804_03438_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438_c2.main := by
  intro a b g F ha hb hsys hfr hrel hind σ hσ ⟨T, f, hT⟩
  obtain ⟨A, B, -, hB, hAB⟩ := hfr
  have hbes : ∀ h : L2, Summable (fun p => ‖inner ℂ (F p) h‖ ^ 2) ∧
      ∑' p, ‖inner ℂ (F p) h‖ ^ 2 ≤ B * ‖h‖ ^ 2 := fun h => ⟨(hAB h).1, (hAB h).2.2⟩
  have hiso : ∀ (m n s : ℤ) (c : ℤ → ℂ) (t : Finset ℤ),
      ‖∑ i ∈ t, c i • F (m, n + s * i)‖ = ‖∑ i ∈ t, c i • F (0, s * i)‖ := by
    rcases hsys with h | h
    · exact norm_gabor h
    · exact norm_wavelet ha h
  obtain ⟨d, hd0, hds, hdF⟩ := hrel
  -- the relation along the enumeration
  set c : ℤ → ℂ := fun i => d (σ i) with hc
  have hcs : Summable (fun i => ‖c i‖ ^ 2) := (σ.summable_iff (f := fun p => ‖d p‖ ^ 2)).2 hds
  have hc0 : c ≠ 0 := by
    intro h; apply hd0; funext p
    have := congrFun h (σ.symm p); simpa [hc] using this
  have hcF : HasSum (fun i => c i • F (σ i)) 0 :=
    (σ.hasSum_iff (f := fun p => d p • F p)).2 hdF
  have hshift : ∀ q : ℤ, HasSum (fun i => c i • F (σ (q + i))) 0 := by
    intro q
    have h := hcF.mapL ((T ^ q : L2 ≃L[ℂ] L2) : L2 →L[ℂ] L2)
    rw [map_zero] at h
    convert h using 2 with i
    rw [map_smul, hT, hT, zpow_add]; rfl
  -- finite Bessel bounds along injective reindexings
  have hbound : ∀ (e : ℤ → ℤ × ℤ), Function.Injective e → ∀ t : Finset ℤ,
      ‖∑ i ∈ t, c i • F (e i)‖ ^ 2 ≤ B * ∑ i ∈ t, ‖c i‖ ^ 2 := by
    intro e he t
    refine synth (fun i => F (e i)) B hB (fun h => ⟨(hbes h).1.comp_injective he, ?_⟩) c t
    exact ((hbes h).1.comp_injective he |>.tsum_le_tsum_of_inj e he (fun _ _ => by positivity)
      (fun _ => le_rfl) (hbes h).1).trans (hbes h).2
  have hsum : ∀ (e : ℤ → ℤ × ℤ), Function.Injective e → Summable (fun i => c i • F (e i)) := by
    intro e he
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hcs (ε ^ 2 / B) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), lt_div_iff₀ hB] at h1
    have h2 := hbound e he t
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  -- the symmetric windows
  have hwin : Tendsto (fun L : ℕ => Finset.Icc (-(L : ℤ)) L) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun p q h => ?_) (fun x => ⟨x.natAbs, ?_⟩)
    · exact Finset.Icc_subset_Icc (by simpa using h) (by simpa using h)
    · rw [Finset.mem_Icc]; omega
  have hinj : ∀ s : ℤ, (s = 1 ∨ s = -1) → Function.Injective (fun i : ℤ => ((0 : ℤ), s * i)) := by
    intro s hs i j h
    have := (Prod.mk.inj h).2
    rcases hs with rfl | rfl <;> simpa using this
  have hne : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∑' i, c i • F (0, s * i) ≠ 0 := by
    intro s hs h0
    have h1 : HasSum (fun i => c i • F (0, s * i)) 0 := h0 ▸ (hsum _ (hinj s hs)).hasSum
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    let es : ℤ ≃ ℤ := ⟨fun i => s * i, fun i => s * i, fun i => by simp [← mul_assoc, hss],
      fun i => by simp [← mul_assoc, hss]⟩
    apply hind
    refine ⟨fun i => c (s * i), fun h => hc0 ?_, (es.summable_iff (f := fun i => ‖c i‖ ^ 2)).2 hcs, ?_⟩
    · funext i
      have := congrFun h (s * i); simpa [← mul_assoc, hss] using this
    · have h2 := (es.hasSum_iff (f := fun i => c i • F (0, s * i))).2 h1
      convert h2 using 2 with i
      simp [es, ← mul_assoc, hss]
  have hlim : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      Tendsto (fun L : ℕ => ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (0, s * i)‖) atTop
        (𝓝 ‖∑' i, c i • F (0, s * i)‖) := fun s hs =>
    (((hsum _ (hinj s hs)).hasSum).comp hwin).norm
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ < ‖∑' i, c i • F (0, (1 : ℤ) * i)‖ ∧
      δ < ‖∑' i, c i • F (0, (-1 : ℤ) * i)‖ := by
    have h1 := norm_pos_iff.2 (hne 1 (Or.inl rfl))
    have h2 := norm_pos_iff.2 (hne (-1) (Or.inr rfl))
    exact ⟨_, half_pos (lt_min h1 h2), (half_lt_self (lt_min h1 h2)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min h1 h2)).trans_le (min_le_right _ _)⟩
  obtain ⟨s0, hs0⟩ := summable_iff_vanishing_norm.1 hcs (δ ^ 2 / B) (by positivity)
  obtain ⟨L, hL0, hL1, hL2⟩ := ((hwin.eventually (eventually_ge_atTop s0)).and
    (((hlim 1 (Or.inl rfl)).eventually (lt_mem_nhds hδ1)).and
      ((hlim (-1) (Or.inr rfl)).eventually (lt_mem_nhds hδ2)))).exists
  obtain ⟨q, m, n, s, hs, hrun⟩ := hσ L
  have hbig : δ < ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ := by
    have h1 : ∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)) =
        ∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (m, n + s * i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hrun i (abs_le.2 (Finset.mem_Icc.1 hi))]
    rw [h1, hiso]
    rcases hs with rfl | rfl
    · exact hL1
    · exact hL2
  have hesig : Function.Injective (fun i => σ (q + i)) := fun i j h => by
    simpa using σ.injective h
  -- but the partial sums over larger sets differ from the window by at most `δ`
  have hle : ∀ t : Finset ℤ, Finset.Icc (-(L : ℤ)) L ⊆ t →
      ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ ≤
        ‖∑ i ∈ t, c i • F (σ (q + i))‖ + δ := by
    intro t ht
    have h1 := Finset.sum_sdiff (f := fun i => c i • F (σ (q + i))) ht
    have h2 := hbound _ hesig (t \ Finset.Icc (-(L : ℤ)) L)
    have h3 := hs0 (t \ Finset.Icc (-(L : ℤ)) L)
      (Finset.disjoint_of_subset_right hL0 Finset.sdiff_disjoint)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), lt_div_iff₀ hB] at h3
    have h4 : ‖∑ i ∈ t \ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ < δ :=
      lt_of_pow_lt_pow_left₀ 2 hδ.le (by linarith)
    rw [← h1]
    have h5 := norm_sub_le (∑ i ∈ t \ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)) +
      ∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)))
      (∑ i ∈ t \ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i)))
    rw [add_sub_cancel_left] at h5
    linarith
  have hfin : ‖∑ i ∈ Finset.Icc (-(L : ℤ)) L, c i • F (σ (q + i))‖ ≤ ‖(0 : L2)‖ + δ :=
    ge_of_tendsto ((Tendsto.norm (hshift q)).add_const δ)
      ((eventually_ge_atTop _).mono hle)
  rw [norm_zero, zero_add] at hfin
  exact absurd hbig (not_lt.2 hfin)
