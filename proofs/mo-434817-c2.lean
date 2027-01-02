import OMAStatements.S_mo_434817_c2
import Mathlib

namespace OMAPf

open MeasureTheory Set Filter Bundle
open scoped Manifold ContDiff Topology
open OMA.S_mo_434817_c2

/-! Real analysis on the equally spaced grid. -/

lemma grid_mem {t : ℝ} (ht : 0 ≤ t) {k i : ℕ} (hi : i ≤ k + 1) : grid t k i ∈ Icc 0 t := by
  unfold grid
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hi' : (i:ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast hi
  constructor
  · have : 0 ≤ t / ((k:ℝ) + 1) := div_nonneg ht hk.le
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    exact mul_nonneg hi0 this
  · calc (i:ℝ) * (t / ((k:ℝ) + 1)) ≤ ((k:ℝ) + 1) * (t / ((k:ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hi' (div_nonneg ht hk.le)
      _ = t := by field_simp

lemma grid_succ_sub (t : ℝ) (k i : ℕ) : grid t k (i+1) - grid t k i = t / ((k:ℝ) + 1) := by
  unfold grid; push_cast; ring

lemma grid_nonneg {t : ℝ} (ht : 0 ≤ t) (k i : ℕ) : 0 ≤ grid t k i := by
  unfold grid
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  exact mul_nonneg (Nat.cast_nonneg i) (div_nonneg ht hk.le)

lemma grid_mono {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : Monotone (grid t k) := by
  intro a b hab
  unfold grid
  have : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  exact mul_le_mul_of_nonneg_right this (div_nonneg ht hk.le)

lemma covSum_congr {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {f f' h h' : ℝ → ℝ}
    (hf : EqOn f f' (Icc 0 t)) (hh : EqOn h h' (Icc 0 t)) :
    covSum t k f h = covSum t k f' h' := by
  unfold covSum
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  have h1 : grid t k (i+1) ∈ Icc 0 t := grid_mem ht (by omega)
  have h2 : grid t k i ∈ Icc 0 t := grid_mem ht (by omega)
  rw [hf h1, hf h2, hh h1, hh h2]

lemma var_sum_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) {V : ℝ → ℝ} (hV : BoundedVariationOn V (Ici 0)) :
    ∑ i ∈ Finset.range (k+1), |V (grid t k (i+1)) - V (grid t k i)| ≤
      (eVariationOn V (Ici 0)).toReal := by
  have hmem : ∀ i, grid t k i ∈ Ici (0:ℝ) := fun i => grid_nonneg ht k i
  have h1 := eVariationOn.sum_le (f := V) (n := k+1) (grid_mono ht k) hmem
  have h2 : (∑ i ∈ Finset.range (k+1), edist (V (grid t k (i+1))) (V (grid t k i))) =
      ENNReal.ofReal (∑ i ∈ Finset.range (k+1), |V (grid t k (i+1)) - V (grid t k i)|) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [edist_dist, Real.dist_eq]
  rw [h2] at h1
  have h3 := ENNReal.toReal_mono hV h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => abs_nonneg _))] at h3

lemma covSum_tendsto_zero {t : ℝ} (ht : 0 < t) {f V : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hV : BoundedVariationOn V (Ici 0)) : Tendsto (fun k => covSum t k f V) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ : ∃ L, L = (eVariationOn V (Ici 0)).toReal := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; exact ENNReal.toReal_nonneg
  have huc : UniformContinuousOn f (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hf.mono Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL1 : 0 < L + 1 := by linarith
  have hεL : 0 < ε / (L + 1) := div_pos hε hL1
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (L + 1)) hεL
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hstep : t / ((k:ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hk1]
    have h1 : t / δ < (k:ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hsumV := var_sum_le ht.le k hV
  rw [← hL] at hsumV
  rw [Real.dist_eq, sub_zero]
  unfold covSum
  calc |∑ i ∈ Finset.range (k+1), (f (grid t k (i+1)) - f (grid t k i)) *
          (V (grid t k (i+1)) - V (grid t k i))|
      ≤ ∑ i ∈ Finset.range (k+1), |(f (grid t k (i+1)) - f (grid t k i)) *
          (V (grid t k (i+1)) - V (grid t k i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k+1), (ε / (L+1)) * |V (grid t k (i+1)) - V (grid t k i)| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hi' : i < k + 1 := Finset.mem_range.1 hi
        have hpos : 0 < t / ((k:ℝ) + 1) := div_pos ht hk1
        have hd : dist (grid t k (i+1)) (grid t k i) < δ := by
          rw [Real.dist_eq, grid_succ_sub, abs_of_pos hpos]
          exact hstep
        have := hδf (grid t k (i+1)) (grid_mem ht.le (by omega)) (grid t k i)
          (grid_mem ht.le (by omega)) hd
        rw [Real.dist_eq] at this
        exact this.le
    _ = (ε / (L+1)) * ∑ i ∈ Finset.range (k+1), |V (grid t k (i+1)) - V (grid t k i)| := by
        rw [Finset.mul_sum]
    _ ≤ (ε / (L+1)) * L := mul_le_mul_of_nonneg_left hsumV hεL.le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL1]
        nlinarith

lemma covSum_diff_tendsto {t : ℝ} (ht : 0 < t) {N1 N2 Y1 Y2 : ℝ → ℝ}
    (hN1 : ContinuousOn N1 (Ici 0)) (hN2 : ContinuousOn N2 (Ici 0))
    (hV1c : ContinuousOn (Y1 - N1) (Ici 0)) (hV1 : BoundedVariationOn (Y1 - N1) (Ici 0))
    (_hV2c : ContinuousOn (Y2 - N2) (Ici 0)) (hV2 : BoundedVariationOn (Y2 - N2) (Ici 0)) :
    Tendsto (fun k => covSum t k Y1 Y2 - covSum t k N1 N2) atTop (𝓝 0) := by
  have key : ∀ k, covSum t k N1 (Y2 - N2) + covSum t k N2 (Y1 - N1) +
      covSum t k (Y1 - N1) (Y2 - N2) = covSum t k Y1 Y2 - covSum t k N1 N2 := by
    intro k
    unfold covSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    ring
  have := ((covSum_tendsto_zero ht hN1 hV2).add (covSum_tendsto_zero ht hN2 hV1)).add
    (covSum_tendsto_zero ht hV1c hV2)
  rw [show (0:ℝ) + 0 + 0 = 0 by norm_num] at this
  exact this.congr key

lemma pathwise {t : ℝ} (ht : 0 < t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {N1 N2 Y1 Y2 N1' N2' Y1' Y2' : ℝ → ℝ} {a a' : ℝ}
    (hN1 : ContinuousOn N1 (Ici 0)) (hN2 : ContinuousOn N2 (Ici 0))
    (hV1c : ContinuousOn (Y1 - N1) (Ici 0)) (hV1 : BoundedVariationOn (Y1 - N1) (Ici 0))
    (hV2c : ContinuousOn (Y2 - N2) (Ici 0)) (hV2 : BoundedVariationOn (Y2 - N2) (Ici 0))
    (hN1' : ContinuousOn N1' (Ici 0)) (hN2' : ContinuousOn N2' (Ici 0))
    (hV1c' : ContinuousOn (Y1' - N1') (Ici 0)) (hV1' : BoundedVariationOn (Y1' - N1') (Ici 0))
    (hV2c' : ContinuousOn (Y2' - N2') (Ici 0)) (hV2' : BoundedVariationOn (Y2' - N2') (Ici 0))
    (hlim : Tendsto (fun k => covSum t (φ k) N1 N2) atTop (𝓝 a))
    (hlim' : Tendsto (fun k => covSum t (φ k) N1' N2') atTop (𝓝 a'))
    (heq1 : EqOn Y1 Y1' (Icc 0 t)) (heq2 : EqOn Y2 Y2' (Icc 0 t)) : a = a' := by
  have d1 := (covSum_diff_tendsto ht hN1 hN2 hV1c hV1 hV2c hV2).comp hφ
  have d2 := (covSum_diff_tendsto ht hN1' hN2' hV1c' hV1' hV2c' hV2').comp hφ
  have e1 : Tendsto (fun k => covSum t (φ k) Y1 Y2) atTop (𝓝 a) := by
    have := hlim.add d1
    rw [add_zero] at this
    refine this.congr (fun k => ?_)
    show covSum t (φ k) N1 N2 + (covSum t (φ k) Y1 Y2 - covSum t (φ k) N1 N2) =
      covSum t (φ k) Y1 Y2
    ring
  have e2 : Tendsto (fun k => covSum t (φ k) Y1' Y2') atTop (𝓝 a') := by
    have := hlim'.add d2
    rw [add_zero] at this
    refine this.congr (fun k => ?_)
    show covSum t (φ k) N1' N2' + (covSum t (φ k) Y1' Y2' - covSum t (φ k) N1' N2') =
      covSum t (φ k) Y1' Y2'
    ring
  have e3 : (fun k => covSum t (φ k) Y1 Y2) = (fun k => covSum t (φ k) Y1' Y2') :=
    funext (fun k => covSum_congr ht.le (φ k) heq1 heq2)
  rw [e3] at e1
  exact tendsto_nhds_unique e1 e2

lemma ae_common_subseq {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} (hQP : Q ≪ P)
    {fP fQ : ℕ → Ω → ℝ} {gP gQ : Ω → ℝ} (hP : TendstoInMeasure P fP atTop gP)
    (hQ : TendstoInMeasure Q fQ atTop gQ) :
    ∀ᵐ w ∂Q, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun k => fP (φ k) w) atTop (𝓝 (gP w)) ∧
      Tendsto (fun k => fQ (φ k) w) atTop (𝓝 (gQ w)) := by
  obtain ⟨ns1, hns1, h1⟩ := hP.exists_seq_tendsto_ae
  have h1Q : ∀ᵐ w ∂Q, Tendsto (fun i => fP (ns1 i) w) atTop (𝓝 (gP w)) := hQP.ae_le h1
  obtain ⟨ns2, hns2, h2⟩ := (hQ.comp hns1.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h1Q, h2] with w hw1 hw2
  exact ⟨ns1 ∘ ns2, hns1.tendsto_atTop.comp hns2.tendsto_atTop,
    hw1.comp hns2.tendsto_atTop, hw2⟩

lemma deriv_eq_of_eventually {fa fb : ℝ → ℝ} {a b : ℝ}
    (ha : HasDerivWithinAt fa a (Ioi 0) 0) (hb : HasDerivWithinAt fb b (Ioi 0) 0)
    (h0 : fa 0 = fb 0)
    (hev : ∀ᶠ n : ℕ in atTop, fa (1 / ((n:ℝ) + 1)) = fb (1 / ((n:ℝ) + 1))) : a = b := by
  have hs : (0:ℝ) ∉ Ioi (0:ℝ) := by simp
  rw [hasDerivWithinAt_iff_tendsto_slope' hs] at ha hb
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝[Ioi 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall (fun n => ?_)⟩
    simp only [mem_Ioi]
    positivity
  have h1 := ha.comp ht
  have h2 := hb.comp ht
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hev] with n hn
  simp only [Function.comp_apply, slope_def_field, hn, h0]

lemma mat_eq {d : ℕ} {D G1 G2 : Matrix (Fin d) (Fin d) ℝ} (h1 : D * G1 = 1) (h2 : D * G2 = 1) :
    G1 = G2 := by
  have h3 : G1 * D = 1 := mul_eq_one_comm.mp h1
  calc G1 = G1 * (D * G2) := by rw [h2, mul_one]
    _ = G1 * D * G2 := by rw [mul_assoc]
    _ = G2 := by rw [h3, one_mul]

/-! Linear algebra: a bilinear form is determined by its Gram matrix in a frame. -/

lemma bilin_ext {d : ℕ} (G1 G2 : Coord d →L[ℝ] Coord d →L[ℝ] ℝ) (T T' : Coord d →L[ℝ] Coord d)
    (hTT : ∀ v, T (T' v) = v)
    (h : ∀ i j : Fin d, G1 (T (Pi.single i 1)) (T (Pi.single j 1)) =
      G2 (T (Pi.single i 1)) (T (Pi.single j 1))) :
    ∀ v w, G1 v w = G2 v w := by
  have hB : (LinearMap.mk₂ ℝ (fun a b => G1 (T a) (T b)) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) :
        Coord d →ₗ[ℝ] Coord d →ₗ[ℝ] ℝ) =
      LinearMap.mk₂ ℝ (fun a b => G2 (T a) (T b)) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) := by
    refine LinearMap.ext_basis (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) (fun i j => ?_)
    simp only [LinearMap.mk₂_apply, Pi.basisFun_apply]
    exact h i j
  intro v w
  have := LinearMap.congr_fun₂ hB (T' v) (T' w)
  simp only [LinearMap.mk₂_apply] at this
  rwa [hTT, hTT] at this

lemma gram_inj {d : ℕ} {B : Type} [TopologicalSpace B] [ChartedSpace (Coord d) B]
    [IsManifold 𝓘(ℝ, Coord d) ∞ B] (g h : MetricField d B) {c y : B}
    (hy : y ∈ (chartAt (Coord d) c).source) (hG : gram g c y = gram h c y) :
    g.inner y = h.inner y := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ, Coord d) c).source := by rwa [extChartAt_source]
  have hyy : y ∈ (extChartAt 𝓘(ℝ, Coord d) y).source := mem_extChartAt_source y
  have hTT' : ∀ v : Coord d, tangentCoordChange 𝓘(ℝ, Coord d) c y y
      (tangentCoordChange 𝓘(ℝ, Coord d) y c y v) = v := fun v =>
    (tangentCoordChange_comp ⟨⟨hyy, hy'⟩, hyy⟩).trans (tangentCoordChange_self hyy)
  ext v w
  exact bilin_ext (g.inner y) (h.inner y) (tangentCoordChange 𝓘(ℝ, Coord d) c y y)
    (tangentCoordChange 𝓘(ℝ, Coord d) y c y) hTT'
    (fun i j => by
      have := congrFun (congrFun hG i) j
      simp only [gram, frame, Matrix.of_apply] at this
      exact this) v w

/-! Topology: the set where two continuous sections agree is closed. -/

lemma isClosed_eq_section {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, Zero (E x)] [FiberBundle F E] {s1 s2 : ∀ x, E x}
    (h1 : Continuous fun x => TotalSpace.mk' F x (s1 x))
    (h2 : Continuous fun x => TotalSpace.mk' F x (s2 x)) :
    IsClosed {x | s1 x = s2 x} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x0 hx0'
  have hx0 : ¬ s1 x0 = s2 x0 := hx0'
  have hb := FiberBundle.mem_baseSet_trivializationAt F E x0
  have c1 := (FiberBundle.continuousAt_section F x0).1 h1.continuousAt
  have c2 := (FiberBundle.continuousAt_section F x0).1 h2.continuousAt
  have hne : (trivializationAt F E x0 ⟨x0, s1 x0⟩).2 - (trivializationAt F E x0 ⟨x0, s2 x0⟩).2
      ≠ 0 := by
    intro heq
    apply hx0
    have heq' := congrArg ((trivializationAt F E x0).symm x0) (sub_eq_zero.1 heq)
    rwa [Trivialization.symm_apply_apply_mk _ hb, Trivialization.symm_apply_apply_mk _ hb] at heq'
  filter_upwards [(c1.sub c2).eventually_ne hne] with x hx
  show ¬ s1 x = s2 x
  intro hx'
  apply hx
  simp only [Pi.sub_apply]
  rw [hx', sub_self]

/-! The pathwise identification at a fixed time and chart. -/

lemma coordInc_eqOn {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coord n) M]
    [IsManifold 𝓘(ℝ, Coord n) ∞ M] {Ω : Type} [MeasurableSpace Ω] {X : ℝ → Ω → M} {c : M}
    {s t : ℝ} {τ1 τ2 : Ω → ℝ} {i : Fin n} {w : Ω} (h1 : s + t ≤ τ1 w) (h2 : s + t ≤ τ2 w) :
    EqOn (coordInc X c s τ1 i w) (coordInc X c s τ2 i w) (Icc 0 t) := by
  intro u hu
  have hu2 := hu.2
  simp only [coordInc]
  rw [min_eq_left (by linarith), min_eq_left (by linarith)]

lemma key {d : ℕ} {B : Type} [TopologicalSpace B] [ChartedSpace (Coord d) B]
    [IsManifold 𝓘(ℝ, Coord d) ∞ B] (g h : MetricField d B) {W : Type} [m : MeasurableSpace W]
    {P Q : Measure W} (hQP : Q ≪ P) (X : ℝ → W → B) {FP FQ : Filtration ℝ m} (s : ℝ) (c : B)
    (hP : LocalSDE g X P FP s c) (hQ : LocalSDE h X Q FQ s c) :
    ∀ᵐ w ∂Q, X s w ∈ (chartAt (Coord d) c).source → g.inner (X s w) = h.inner (X s w) := by
  obtain ⟨τP, NP, AP, -, -, hconvP, haeP⟩ := hP
  obtain ⟨τQ, NQ, AQ, -, -, hconvQ, haeQ⟩ := hQ
  have haeP' := hQP.ae_le haeP
  have hsub : ∀ᵐ w ∂Q, ∀ n : ℕ, ∀ i j : Fin d, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun k => covSum (1 / ((n:ℝ) + 1)) (φ k) (noise NP s i w) (noise NP s j w)) atTop
        (𝓝 (AP i j (1 / ((n:ℝ) + 1)) w)) ∧
      Tendsto (fun k => covSum (1 / ((n:ℝ) + 1)) (φ k) (noise NQ s i w) (noise NQ s j w)) atTop
        (𝓝 (AQ i j (1 / ((n:ℝ) + 1)) w)) := by
    refine ae_all_iff.2 (fun n => ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ?_)))
    have htpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hcs := ae_common_subseq hQP (hconvP i j _ htpos) (hconvQ i j _ htpos)
    exact hcs
  filter_upwards [haeP', haeQ, hsub] with w hwP hwQ hws hxs
  obtain ⟨⟨-, -, hiffP⟩, hcontP, hA0P, hderP⟩ := hwP
  obtain ⟨⟨-, -, hiffQ⟩, hcontQ, hA0Q, hderQ⟩ := hwQ
  have hτP : s < τP w := hiffP.2 hxs
  have hτQ : s < τQ w := hiffQ.2 hxs
  obtain ⟨-, DP, hDP, hdP⟩ := hderP 0 le_rfl (by rw [add_zero]; exact hτP)
  obtain ⟨-, DQ, hDQ, hdQ⟩ := hderQ 0 le_rfl (by rw [add_zero]; exact hτQ)
  rw [add_zero] at hDP hDQ
  have hmin : 0 < min (τP w) (τQ w) - s := by
    have := lt_min hτP hτQ
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < min (τP w) (τQ w) - s :=
    (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ hmin
  have hAeq : ∀ i j, ∀ᶠ n : ℕ in atTop,
      AP i j (1 / ((n:ℝ) + 1)) w = AQ i j (1 / ((n:ℝ) + 1)) w := by
    intro i j
    filter_upwards [hev] with n hn
    have htpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hle1 : s + 1 / ((n:ℝ) + 1) ≤ τP w := by
      have := min_le_left (τP w) (τQ w)
      linarith
    have hle2 : s + 1 / ((n:ℝ) + 1) ≤ τQ w := by
      have := min_le_right (τP w) (τQ w)
      linarith
    obtain ⟨φ, hφ, hlimP, hlimQ⟩ := hws n i j
    exact pathwise htpos hφ (hcontP i).1 (hcontP j).1 (hcontP i).2.1 (hcontP i).2.2
      (hcontP j).2.1 (hcontP j).2.2 (hcontQ i).1 (hcontQ j).1 (hcontQ i).2.1 (hcontQ i).2.2
      (hcontQ j).2.1 (hcontQ j).2.2 hlimP hlimQ (coordInc_eqOn hle1 hle2)
      (coordInc_eqOn hle1 hle2)
  have hD : DP = DQ := by
    ext i j
    exact deriv_eq_of_eventually (hdP i j) (hdQ i j)
      (by show AP i j 0 w = AQ i j 0 w; rw [hA0P, hA0Q]) (hAeq i j)
  rw [← hD] at hDQ
  exact gram_inj g h hxs (mat_eq hDP hDQ)

end OMAPf

open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_434817_c2.main := by
  intro d B _ _ _ _ _ g h W _ P Q _ _ X hQP hgP hhQ
  obtain ⟨FP, -, -, hlocP⟩ := hgP
  obtain ⟨FQ, -, hcontQ, hlocQ⟩ := hhQ
  obtain ⟨C, hCc, hCU⟩ := TopologicalSpace.countable_cover_nhds
    (fun c : B => chart_source_mem_nhds (OMA.S_mo_434817_c2.Coord d) c)
  have hSc : IsClosed {y : B | g.inner y = h.inner y} :=
    OMAPf.isClosed_eq_section g.contMDiff.continuous h.contMDiff.continuous
  have hrat : ∀ᵐ w ∂Q, ∀ q : ℚ, (q:ℝ) ∈ Ico (0:ℝ) 1 → g.inner (X q w) = h.inner (X q w) := by
    refine ae_all_iff.2 (fun q => ?_)
    by_cases hq : (q:ℝ) ∈ Ico (0:ℝ) 1
    · have hall : ∀ᵐ w ∂Q, ∀ c ∈ C, X q w ∈ (chartAt (OMA.S_mo_434817_c2.Coord d) c).source →
          g.inner (X q w) = h.inner (X q w) :=
        (ae_ball_iff hCc).2 (fun c _ =>
          OMAPf.key g h hQP X (q:ℝ) c (hlocP q hq c) (hlocQ q hq c))
      filter_upwards [hall] with w hw _
      have hmem : X q w ∈ ⋃ c ∈ C, (chartAt (OMA.S_mo_434817_c2.Coord d) c).source := by
        rw [hCU]; trivial
      simp only [mem_iUnion] at hmem
      obtain ⟨c, hc, hmem⟩ := hmem
      exact hw c hc hmem
    · exact Eventually.of_forall (fun w h' => absurd h' hq)
  have part1 : ∀ᵐ w ∂Q, ∀ s ∈ Ico (0:ℝ) 1, g.inner (X s w) = h.inner (X s w) := by
    filter_upwards [hrat, hcontQ] with w hw hcw
    intro s hs
    have hsR : s ∈ closure (Ico (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : Ioo (0:ℝ) 1 ⊆ closure (Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 : closure (Ioo (0:ℝ) 1) ⊆ closure (Ioo (0:ℝ) 1 ∩ range ((↑) : ℚ → ℝ)) :=
        closure_minimal h1 isClosed_closure
      rw [closure_Ioo zero_ne_one] at h2
      exact closure_mono (inter_subset_inter_left _ Ioo_subset_Ico_self)
        (h2 (Ico_subset_Icc_self hs))
    have hcw' : ContinuousWithinAt (fun t => X t w) (Ico 0 1 ∩ range ((↑) : ℚ → ℝ)) s :=
      (hcw s hs).mono inter_subset_left
    have hcl := hcw'.mem_closure_image hsR
    have hsub : (fun t => X t w) '' (Ico 0 1 ∩ range ((↑) : ℚ → ℝ)) ⊆
        {y : B | g.inner y = h.inner y} := by
      rintro _ ⟨t, ⟨ht, q, rfl⟩, rfl⟩
      exact hw q ht
    exact closure_minimal hsub hSc hcl
  refine ⟨part1, fun hfull => ?_⟩
  have hdense : Dense {y : B | g.inner y = h.inner y} := by
    rw [dense_iff_inter_open]
    intro U hU hne
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    obtain ⟨s, hs, hQs⟩ := hfull U hU hne
    apply hQs
    rw [ae_iff] at part1
    refine measure_mono_null (fun w hw => ?_) part1
    show ¬ ∀ s ∈ Ico (0:ℝ) 1, g.inner (X s w) = h.inner (X s w)
    intro hall
    have hin : X s w ∈ U ∩ {y : B | g.inner y = h.inner y} := ⟨hw, hall s hs⟩
    rw [hcon] at hin
    exact hin
  have hS : {y : B | g.inner y = h.inner y} = univ := by
    rw [← hSc.closure_eq]
    exact hdense.closure_eq
  funext y
  have hy : y ∈ {y : B | g.inner y = h.inner y} := by
    rw [hS]; trivial
  exact hy
