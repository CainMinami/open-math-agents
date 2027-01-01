import OMAStatements.S_mo_79478_c2

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OMA.S_mo_79478_c2
noncomputable section

variable {n T : ℕ} (p : Prior n) (y : Fin T → Fin n → ℝ)

private instance normProb (k : ℕ) : IsProbabilityMeasure (normals k) := by
  unfold normals
  infer_instance

private instance mixingProb (k : ℕ) : IsProbabilityMeasure (mixing p k) := by
  have := isProbabilityMeasure_gammaMeasure p.hax p.hrx
  have := isProbabilityMeasure_gammaMeasure
    (add_pos_of_pos_of_nonneg p.hay (show 0 ≤ (n : ℝ) * k / 2 by positivity)) p.hry
  unfold mixing
  infer_instance

private instance baseProb (k : ℕ) : IsProbabilityMeasure (base p k) := by
  unfold base
  infer_instance

private lemma measurableBeta : Measurable (beta (T := T) p) := by
  unfold beta
  fun_prop

private lemma measurableH (i : Fin n) : Measurable (fun z : Draw n T => loading p z i) := by
  unfold loading
  fun_prop

private lemma measurableX (t : Fin T) : Measurable (fun z => state p z t) := by
  unfold state OMA.S_mo_79478_c2.beta
  fun_prop

private lemma measurableW : Measurable (weight p y) := by
  unfold weight rss loading state beta
  fun_prop

private lemma tilt :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Draw n T, 0 < z.1.2.1 →
      gammaPDFReal p.ay p.ry z.1.2.1 * likelihood p y z =
        C * gammaPDFReal (p.ay + (n : ℝ) * T / 2) p.ry z.1.2.1 * (weight p y z).toReal := by
  let d := (n : ℝ) * T / 2
  let k := fun a : ℝ => p.ry ^ a / Real.Gamma a
  have hk (a : ℝ) (ha : 0 < a) : 0 < k a :=
    div_pos (Real.rpow_pos_of_pos p.hry _) (Real.Gamma_pos_of_pos ha)
  have hd := hk (p.ay + d) (add_pos_of_pos_of_nonneg p.hay (by unfold d; positivity))
  refine ⟨k p.ay / k (p.ay + d), div_pos (hk _ p.hay) hd, ?_⟩
  intro z hv
  simp only [likelihood, weight, abs_of_pos hv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    gammaPDFReal, if_pos hv.le]
  rw [show p.ay + (n : ℝ) * T / 2 - 1 = (p.ay - 1) + d by unfold d; ring,
    Real.rpow_add hv]
  change k p.ay * _ * _ * (_ * _) = k p.ay / k (p.ay + d) * (k (p.ay + d) * _ * _) * _
  rw [mul_assoc (k (p.ay + d)), ← mul_assoc (k p.ay / k (p.ay + d)), div_mul_cancel₀ _ hd.ne']
  ring

private lemma posteriorFacts :
    IsProbabilityMeasure (posterior p y) ∧ base p T ≪ posterior p y ∧
    posterior p y ≪ base p T := by
  let M := (base p T).withDensity (weight p y)
  have ac : base p T ≪ M := by
    apply withDensity_absolutelyContinuous' (measurableW p y).aemeasurable
    exact ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have nz : M univ ≠ 0 := (ac.pos_mono (by simp)).ne'
  have fin : M univ ≠ ∞ := by
    have bound : M univ ≤ 1 := by
      unfold M
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc
        _ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂base p T := by
          apply lintegral_mono
          intro z
          unfold weight rss
          apply ENNReal.ofReal_le_one.mpr
          apply Real.exp_le_one_iff.mpr
          exact neg_nonpos.mpr (by positivity)
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top bound
  refine ⟨⟨?_⟩, ac.smul_right (ENNReal.inv_ne_zero.mpr fin),
    (withDensity_absolutelyContinuous _ _).smul_left _⟩
  change ((M univ)⁻¹ • M) univ = 1
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel nz fin]

private def reflect (z : Draw n T) : Draw n T := (z.1, -z.2.1, -z.2.2)

private lemma reflectH (z : Draw n T) (i : Fin n) :
    loading p (reflect z) i = -loading p z i := by
  simp [loading, reflect]

private lemma reflectX (z : Draw n T) (t : Fin T) :
    state p (reflect z) t = -state p z t := by
  simp [state, beta, reflect, neg_div, Finset.sum_neg_distrib]

private lemma reflectW (z : Draw n T) : weight p y (reflect z) = weight p y z := by
  simp only [weight, rss, reflectH, reflectX, neg_mul_neg]
  rfl

private lemma normalNeg (k : ℕ) :
    MeasurePreserving (fun z => -z) (normals k) (normals k) := by
  have h : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi (fun _ : Fin k => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) (f := fun _ x => -x) (fun _ => h)

private lemma reflectPosterior :
    MeasurePreserving reflect (posterior p y) (posterior p y) := by
  have h : MeasurePreserving reflect (base p T) (base p T) :=
    (MeasurePreserving.id (mixing p T)).prod ((normalNeg n).prod (normalNeg T))
  refine ⟨h.measurable, ?_⟩
  unfold posterior
  dsimp only
  rw [Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (h.measurable hs),
    ← lintegral_indicator hs, ← h.lintegral_comp ((measurableW p y).indicator hs)]
  apply lintegral_congr
  intro z
  by_cases hz : reflect z ∈ s
  · rw [indicator_of_mem (show z ∈ reflect ⁻¹' s from hz), indicator_of_mem hz, reflectW]
  · rw [indicator_of_notMem (show z ∉ reflect ⁻¹' s from hz), indicator_of_notMem hz]

private lemma stationary (P : Measure (Draw n T)) [IsProbabilityMeasure P] :
    sweep p P P = P := by
  have step {E : Type} [MeasurableSpace E] (f : Draw n T → E) (hf : Measurable f) :
      refresh P f P = P := by
    unfold refresh
    rw [condDistrib_comp_map hf.aemeasurable measurable_id.aemeasurable, Measure.map_id]
  have hX : Measurable (state (T := T) p) := measurable_pi_iff.mpr (measurableX p)
  have hH : Measurable (loading (T := T) p) := measurable_pi_iff.mpr (measurableH p)
  have hb : Measurable (beta (T := T) p) := measurableBeta p
  unfold sweep
  dsimp only
  rw [step _ (by fun_prop), step _ (by fun_prop), step _ (by fun_prop)]

private lemma uniqueMedian (P : Measure (Draw n T)) [IsProbabilityMeasure P]
    (hP : MeasurePreserving reflect P P) (f : Draw n T → ℝ)
    (hf : Measurable f) (odd : ∀ z, f (reflect z) = -f z)
    (small : ∀ r : ℝ, 0 < r → P {z | |f z| < r} ≠ 0) :
    (∀ m, Median P f m ↔ m = 0) ∧
    ∀ a : ℝ, a ≠ 0 → P.real {z | |f z - a| < |a| / 2} < 1/2 := by
  have symm (r : ℝ) : P.real {z | f z ≤ -r} = P.real {z | r ≤ f z} := by
    have hs : MeasurableSet {z | r ≤ f z} := measurableSet_le measurable_const hf
    unfold Measure.real
    rw [← hP.measure_preimage hs.nullMeasurableSet]
    congr 2
    ext z
    simp only [mem_ofPred_eq, mem_preimage, odd]
    constructor <;> intro h <;> linarith
  have tails (r : ℝ) (hr : 0 < r) : P.real {z | r ≤ f z} < 1/2 := by
    let L := {z | f z ≤ -r}
    let R := {z | r ≤ f z}
    let C := {z | |f z| < r}
    have hC : MeasurableSet C := measurableSet_lt hf.abs measurable_const
    have hR : MeasurableSet R := measurableSet_le measurable_const hf
    have hd : Disjoint L R := by
      rw [disjoint_left]
      intro z (hz : f z ≤ -r) (hz' : r ≤ f z)
      linarith
    have he : Disjoint (L ∪ R) C := by
      rw [disjoint_left]
      intro z hz (hc : |f z| < r)
      obtain ⟨ha, hb⟩ := abs_lt.mp hc
      rcases hz with hz | hz
      · exact ha.not_ge hz
      · exact hb.not_ge hz
    have bound : P.real ((L ∪ R) ∪ C) ≤ 1 := measureReal_le_one
    rw [measureReal_union he hC, measureReal_union hd hR] at bound
    have pos : 0 < P.real C :=
      lt_of_le_of_ne measureReal_nonneg (((measureReal_ne_zero_iff (μ := P) (s := C)).mpr (small r hr)).symm)
    have eq : P.real L = P.real R := symm r
    change P.real R < 1/2
    linarith
  constructor
  case right =>
    intro a ha
    have hr : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
    rcases lt_or_gt_of_ne ha with h | h
    · have hl := tails _ hr
      rw [← symm] at hl
      refine lt_of_le_of_lt (measureReal_mono ?_) hl
      intro z (hz : |f z - a| < |a| / 2)
      change f z ≤ -(|a| / 2)
      rw [abs_of_neg h] at hz ⊢
      linarith [(abs_lt.mp hz).2]
    · refine lt_of_le_of_lt (measureReal_mono ?_) (tails _ hr)
      intro z (hz : |f z - a| < |a| / 2)
      change |a| / 2 ≤ f z
      rw [abs_of_pos h] at hz ⊢
      linarith [(abs_lt.mp hz).1]
  intro m
  constructor
  · rintro ⟨hl, hr⟩
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have h := symm (-m)
      rw [neg_neg] at h
      exact False.elim ((tails (-m) (neg_pos.mpr hm)).not_ge (h ▸ hl))
    · exact hm
    · exact False.elim ((tails m hm).not_ge hr)
  · rintro rfl
    have eq := symm 0
    rw [neg_zero] at eq
    have bd := measureReal_union_le (μ := P) {z | f z ≤ 0} {z | 0 ≤ f z}
    have hu : {z | f z ≤ 0} ∪ {z | 0 ≤ f z} = univ := by
      exact eq_univ_of_forall fun z => le_total (f z) 0
    rw [hu, probReal_univ] at bd
    constructor <;> linarith

private instance normOpen (k : ℕ) : (normals k).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold normals
  infer_instance

private lemma nearZero (f : Draw n T → ℝ)
    (hc : ∀ a : Params, Continuous (fun w : Noise n T => f (a, w)))
    (hz : ∀ a : Params, f (a, 0) = 0) (r : ℝ) (hr : 0 < r) :
    posterior p y {z | |f z| < r} ≠ 0 := by
  intro hn
  have h := (posteriorFacts p y).2.1 hn
  unfold base at h
  obtain ⟨a, ha⟩ := (Measure.measure_ae_null_of_prod_null h).exists
  have ho : IsOpen {w : Noise n T | |f (a, w)| < r} :=
    isOpen_lt (hc a).abs continuous_const
  exact ho.measure_ne_zero ((normals n).prod (normals T))
    ⟨0, by change |f (a, 0)| < r; rwa [hz, abs_zero]⟩ ha

private lemma gammaPos (a b : ℝ) : ∀ᵐ x ∂gammaMeasure a b, 0 < x := by
  unfold gammaMeasure
  rw [ae_withDensity_iff (show Measurable (gammaPDF a b) from
    (measurable_gammaPDFReal a b).ennreal_ofReal)]
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
  intro h
  exact lt_of_le_of_ne (le_of_not_gt (fun hn => h (gammaPDF_of_neg hn))) hx.symm

private lemma regular (i : Fin n) :
    ∀ᵐ z ∂posterior p y, 0 < z.1.1 ∧ 0 < z.1.2.1 ∧ loading p z i ≠ 0 := by
  apply (posteriorFacts p y).2.2.ae_le
  have hx : ∀ᵐ a ∂mixing p T, 0 < a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (gammaPos _ _)
  have hy : ∀ᵐ a ∂mixing p T, 0 < a.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (gammaPos _ _))
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hi : ∀ᵐ w ∂normals n, w i ≠ 0 :=
    Measure.ae_eval_ne (fun _ => gaussianReal 0 1) i 0
  have h1 : ∀ᵐ z ∂base p T, 0 < z.1.1 := Measure.quasiMeasurePreserving_fst.ae hx
  have h2 : ∀ᵐ z ∂base p T, 0 < z.1.2.1 := Measure.quasiMeasurePreserving_fst.ae hy
  have h3 : ∀ᵐ z ∂base p T, z.2.1 i ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hi)
  filter_upwards [h1, h2, h3] with z hq hr hzero
  exact ⟨hq, hr, mul_ne_zero (Real.sqrt_pos.2 (div_pos (p.hD i) hr)).ne' hzero⟩

end
end OMA.S_mo_79478_c2

open OMA.S_mo_79478_c2

theorem OMA.solution : type_of% @OMA.S_mo_79478_c2.main := by
  intro n T i _ p y
  dsimp only
  have hp := (posteriorFacts p y).1
  refine ⟨hp, tilt p y, stationary p _, ?_, ?_, regular p y i, ?_⟩
  · intro j
    apply uniqueMedian _ (reflectPosterior p y) _ (measurableH p j) (fun z => reflectH p z j)
    apply nearZero p y
    · intro a
      unfold loading
      dsimp only
      fun_prop
    · intro a
      simp [loading]
  · intro t
    apply uniqueMedian _ (reflectPosterior p y) _ (measurableX p t) (fun z => reflectX p z t)
    apply nearZero p y
    · intro a
      unfold state OMA.S_mo_79478_c2.beta
      dsimp only
      fun_prop
    · intro a
      simp [state]
  · intro H X q hi hq
    dsimp only [anchored]
    refine ⟨div_self hi, mul_pos (sq_pos_of_ne_zero hi) hq, ?_, ?_⟩
    · intro t j
      field_simp
    · intro c hc
      apply Prod.ext
      · funext j
        dsimp only
        field_simp
      · apply Prod.ext
        · funext t
          dsimp only
          field_simp
        · dsimp only
          field_simp
