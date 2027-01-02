import OMAStatements.S_mo_266152_c2

namespace OMA.S_mo_266152_c2
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
variable {n : ℕ}

private theorem sq_meas : MeasurableSet square :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage
    Complex.measurableEquivRealProd.measurable

local instance sq_prob : IsProbabilityMeasure (volume.restrict square) := by
  constructor
  rw [Measure.restrict_apply_univ, square,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

local instance iid_prob (m : ℕ) : IsProbabilityMeasure (iid m) := by
  unfold iid
  infer_instance

private theorem score_meas (σ : Tour n) : Measurable (score σ) := by
  apply Measurable.indicator measurable_const
  unfold wins
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro τ
  apply measurableSet_le <;> unfold lengthOf <;> fun_prop

private theorem weight_meas (i j k : City n) : Measurable (weight i j k) := by
  unfold weight
  apply Measurable.div
  · apply Finset.measurable_fun_sum
    intro σ _
    by_cases h : before σ i = j ∧ after σ i = k
    · simp only [if_pos h]
      exact score_meas σ
    · simp only [if_neg h]
      exact measurable_const
  · exact Finset.measurable_fun_sum _ (fun σ _ => score_meas σ)

private theorem weight_sum (i : City n) (x : Sample n) :
    ∑ j : City n, ∑ k : City n, weight i j k x = 1 := by
  classical
  have h0 : (∑ σ : Tour n, score σ x) ≠ 0 := by
    obtain ⟨σ, hσ, h⟩ := Finset.univ.exists_min_image (lengthOf x) Finset.univ_nonempty
    have hm : x ∈ wins σ := fun τ => h τ (Finset.mem_univ _)
    have hle := Finset.single_le_sum (f := fun τ => score τ x)
      (fun _ _ => zero_le) hσ
    rw [show score σ x = 1 from Set.indicator_of_mem hm _] at hle
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hle)
  have hf : (∑ σ : Tour n, score σ x) ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro σ _
    by_cases h : x ∈ wins σ <;> simp [score, h]
  simp only [weight, div_eq_mul_inv, ← Finset.sum_mul]
  rw [show (∑ j : City n, ∑ k : City n, ∑ σ : Tour n,
      if before σ i = j ∧ after σ i = k then score σ x else 0) =
      ∑ σ : Tour n, score σ x by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (City n)))
          (t := (Finset.univ : Finset (Tour n)))]
        simp [ite_and]]
  exact ENNReal.div_self h0 hf

private theorem weight_le (i j k : City n) (x : Sample n) : weight i j k x ≤ 1 := by
  rw [← weight_sum i x]
  exact le_trans (Finset.single_le_sum (f := fun l => weight i j l x)
    (fun _ _ => zero_le) (Finset.mem_univ k))
    (Finset.single_le_sum (f := fun m => ∑ l, weight i m l x)
      (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem weight_zero (i j k : City n) (h : i = k ∨ j = k) (x : Sample n) :
    weight i j k x = 0 := by
  have hn (σ : Tour n) : ¬ (before σ i = j ∧ after σ i = k) := by
    rintro ⟨rfl,rfl⟩
    rcases h with h | h
    · have e := congrArg σ.symm h
      simp [after] at e
    · have e := σ.injective h
      change σ.symm i - 1 = σ.symm i + 1 at e
      have e' := (sub_eq_iff_eq_add.mp e).symm
      rw [add_assoc, add_eq_left] at e'
      have f := congrArg Fin.val e'
      simp [Fin.val_add_one, Fin.ext_iff] at f
  simp [weight, hn]

private theorem total (i : City n) : binProb i univ = 1 := by
  simp [binProb, weight_sum]

private theorem place_meas (k : City n) :
    Measurable (fun p : ℂ × (Fin (n + 2) → ℂ) => place k p.2 p.1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) k).symm.measurable

private theorem place_other (k : City n) (y : Fin (n + 2) → ℂ) (z : ℂ)
    {i : City n} (hi : i ≠ k) : place k y z i = place k y 0 i := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
  simp [place]

private theorem ang_meas : Measurable (fun p : ℂ × ℂ × ℂ => angle p.1 p.2.1 p.2.2) := by
  simp only [angle, direction, Circle.coe_exp]
  fun_prop

private theorem ang_ray (a b : ℂ) {t r : ℝ} (ht : t ∈ Ioo (-π) π) (hr : 0 < r) :
    angle a b (ray a b t r) = t := by
  unfold angle ray
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _),
      Complex.polarCoord_symm_apply]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨ht.1, ht.2.le⟩

private theorem event_meas {X : Type} [MeasurableSpace X] {a : X → ℝ} {w : X → ℝ≥0∞}
    (ha : Measurable a) (hw : Measurable w) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable fun x => B.indicator (fun _ => w x) (a x) := by
  have he : (fun x => B.indicator (fun _ => w x) (a x)) = (a ⁻¹' B).indicator w := by
    funext x
    by_cases h : a x ∈ B <;> simp [h]
  rw [he]
  exact hw.indicator (hB.preimage ha)

private theorem polar_meas : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

private theorem polar_bin (a b : ℂ) (w : ℂ → ℝ≥0∞) (hw : Measurable w)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ z in square, B.indicator (fun _ => w z) (angle a b z)) =
      ∫⁻ t in B ∩ Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * square.indicator w (ray a b t r) := by
  let F := square.indicator (fun z => B.indicator (fun _ => w z) (angle a b z))
  have hF : Measurable F := by
    apply Measurable.indicator _ sq_meas
    apply event_meas _ hw hB
    exact ang_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let R := fun z => a + rotation (direction a b) z
  have hR : MeasurePreserving R volume volume :=
    (measurePreserving_add_left volume a).comp (rotation (direction a b)).measurePreserving
  rw [← lintegral_indicator sq_meas]
  change (∫⁻ z, F z) = _
  rw [← hR.lintegral_comp hF, ← Complex.lintegral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod, setLIntegral_prod_symm,
      ← setLIntegral_indicator hB]
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * F (ray a b t r) = _
      by_cases hs : ray a b t r ∈ square <;> simp [F, hs, ang_ray a b ht hr, htB]
    · rw [Set.indicator_of_notMem htB]
      apply setLIntegral_eq_zero measurableSet_Ioi
      intro r hr
      change ENNReal.ofReal r * F (ray a b t r) = 0
      by_cases hs : ray a b t r ∈ square <;> simp [F, hs, ang_ray a b ht hr, htB]
  · exact (measurable_fst.ennreal_ofReal.mul
      (hF.comp (hR.measurable.comp polar_meas))).aemeasurable

private theorem ray_meas {X : Type} [MeasurableSpace X] {a b : X → ℂ} {t r : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ht : Measurable t) (hr : Measurable r) :
    Measurable (fun x => ray (a x) (b x) (t x) (r x)) := by
  unfold ray
  apply ha.add
  apply Measurable.mul
  · simp only [direction, Circle.coe_exp]
    fun_prop
  · exact polar_meas.comp (hr.prodMk ht)

private theorem gate_meas {X : Type} [MeasurableSpace X] {z : X → ℂ} {w : X → ℂ → ℝ≥0∞}
    (hz : Measurable z) (hw : Measurable fun x => w x (z x)) :
    Measurable fun x => square.indicator (w x) (z x) := by
  have he : (fun x => square.indicator (w x) (z x)) =
      (z ⁻¹' square).indicator (fun x => w x (z x)) := by
    funext x
    by_cases h : z x ∈ square <;> simp [h]
  rw [he]
  exact hw.indicator (sq_meas.preimage hz)

private theorem radial_meas (i j k : City n) :
    Measurable (Function.uncurry (radial i j k)) := by
  let u := fun y : Fin (n + 2) → ℂ => place k y 0
  have hu : Measurable u := (place_meas k).comp (measurable_const.prodMk measurable_id)
  have hz : Measurable fun p : ((Fin (n+2) → ℂ) × ℝ) × ℝ =>
      ray (u p.1.1 i) (u p.1.1 j) p.1.2 p.2 :=
    ray_meas ((measurable_pi_apply i).comp (hu.comp measurable_fst.fst))
      ((measurable_pi_apply j).comp (hu.comp measurable_fst.fst))
      measurable_fst.snd measurable_snd
  unfold Function.uncurry radial
  apply Measurable.lintegral_prod_right
  apply Measurable.mul
  · exact measurable_snd.ennreal_ofReal
  · apply gate_meas hz
    exact (weight_meas i j k).comp ((place_meas k).comp (hz.prodMk measurable_fst.fst))

private def term (i j k : City n) (B : Set ℝ) (x : Sample n) :=
  B.indicator (fun _ => weight i j k x) (angle (x i) (x j) (x k))

private theorem term_meas (i j k : City n) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (term i j k B) := by
  unfold term
  apply event_meas (w := weight i j k) (a := fun x => angle (x i) (x j) (x k)) _ (weight_meas i j k) hB
  have hm : Measurable (fun x : Sample n => (x i, x j, x k)) := by fun_prop
  exact ang_meas.comp hm

private theorem split_city (k : City n) (f : Sample n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂iid (n+3)) =
      ∫⁻ y, ∫⁻ z in square, f (place k y z) ∂volume ∂iid (n+2) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ => ℂ)
      (fun _ => volume.restrict square) k).symm
  unfold iid
  rw [← h.lintegral_comp hf]
  exact lintegral_prod_symm _ (hf.comp h.measurable).aemeasurable

private theorem term_eq (i j k : City n) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ x, term i j k B x ∂iid (n+3)) =
      ∫⁻ t in B ∩ Ioo (-π) π, ∫⁻ y, radial i j k y t ∂iid (n+2) := by
  rw [split_city k _ (term_meas i j k hB),
      ← lintegral_lintegral_swap (radial_meas i j k).aemeasurable]
  apply lintegral_congr
  intro y
  by_cases h : i = k ∨ j = k
  · simp [term, radial, weight_zero i j k h]
  push Not at h
  have he : ∀ z, term i j k B (place k y z) =
      B.indicator (fun _ => weight i j k (place k y z))
        (angle (place k y 0 i) (place k y 0 j) z) := by
    intro z
    unfold term
    rw [place_other k y z h.1, place_other k y z h.2,
       show place k y z k = z by simp [place]]
  simp_rw [he]
  exact polar_bin _ _ _ ((weight_meas i j k).comp
    ((place_meas k).comp (measurable_id.prodMk measurable_const))) hB

private theorem dens_meas (i : City n) : Measurable (density i) :=
  Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun k _ =>
    (radial_meas i j k).lintegral_prod_left

private theorem law (i : City n) {B : Set ℝ} (hB : MeasurableSet B) :
    binProb i B = ∫⁻ t in B ∩ Ioo (-π) π, density i t := by
  change (∫⁻ x, ∑ j, ∑ k, term i j k B x ∂iid (n+3)) = _
  unfold density
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_fun_sum _
      (fun k _ => term_meas i j k hB)),
      lintegral_finsetSum _ (fun j _ => Finset.measurable_fun_sum _
      (fun k _ => (radial_meas i j k).lintegral_prod_left))]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_finsetSum _ (fun k _ => term_meas i j k hB),
      lintegral_finsetSum _ (fun k _ => (radial_meas i j k).lintegral_prod_left)]
  exact Finset.sum_congr rfl fun k _ => term_eq i j k hB

private theorem ray_radius {a b : ℂ} {t r : ℝ} (ha : a ∈ square)
    (hz : ray a b t r ∈ square) : r ≤ 2 := by
  let z := ray a b t r
  have he : ‖z - a‖ = |r| := by
    simp [z, ray, Circle.norm_coe]
  have h := Complex.norm_le_abs_re_add_abs_im (z - a)
  rw [he, Complex.sub_re, Complex.sub_im] at h
  change (a.re ∈ Icc (0 : ℝ) 1) ∧ (a.im ∈ Icc (0 : ℝ) 1) at ha
  change (z.re ∈ Icc (0 : ℝ) 1) ∧ (z.im ∈ Icc (0 : ℝ) 1) at hz
  simp only [mem_Icc] at ha hz
  have hr : |z.re - a.re| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hi : |z.im - a.im| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  linarith [le_abs_self r]

private theorem radial_bound (i j k : City n) (y : Fin (n + 2) → ℂ) (t : ℝ)
    (ha : place k y 0 i ∈ square) : radial i j k y t ≤ 4 := by
  let a := place k y 0 i
  let b := place k y 0 j
  calc
    radial i j k y t ≤ ∫⁻ r in Ioi (0 : ℝ),
        (Icc (0 : ℝ) 2).indicator (fun _ => (2 : ℝ≥0∞)) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hz : ray a b t r ∈ square
      · have h := ray_radius ha hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show r ∈ Icc (0 : ℝ) 2 from
          ⟨le_of_lt hr, h⟩)]
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal h) (weight_le _ _ _ _)).trans (by simp)
      · rw [Set.indicator_of_notMem hz, mul_zero]
        exact zero_le
    _ ≤ ∫⁻ r : ℝ, (Icc (0 : ℝ) 2).indicator (fun _ => (2 : ℝ≥0∞)) r :=
      setLIntegral_le_lintegral _ _
    _ = 4 := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      norm_num

private theorem center_sq (i k : City n) :
    ∀ᵐ y ∂iid (n+2), place k y 0 i ∈ square := by
  by_cases h : i = k
  · subst i
    apply Filter.Eventually.of_forall
    intro y
    simp [place, square, Complex.measurableEquivRealProd_apply]
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
  simp only [place, Fin.insertNth_apply_succAbove]
  exact (measurePreserving_eval (α := fun _ => ℂ)
    (fun _ => volume.restrict square) l).quasiMeasurePreserving.ae (ae_restrict_mem sq_meas)

private theorem dens_bound (i : City n) (t : ℝ) :
    density i t ≤ 4 * (↑(n + 3) : ℝ≥0∞)^2 := by
  calc
    density i t ≤ ∑ _j : City n, ∑ _k : City n, (4 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have h : (∫⁻ y, radial i j k y t ∂iid (n+2)) ≤ ∫⁻ _y, (4 : ℝ≥0∞) ∂iid (n+2) := by
        apply lintegral_mono_ae
        filter_upwards [center_sq i k] with y hy
        exact radial_bound i j k y t hy
      simpa using h
    _ = _ := by simp [City, nsmul_eq_mul, pow_two, mul_comm, mul_assoc]

/- 巡回反向给出所有获胜排列上的对合。 -/
private def revTour (σ : Tour n) : Tour n := (Equiv.neg _).trans σ

private theorem rev_rev (σ : Tour n) : revTour (revTour σ) = σ := by
  ext p
  simp [revTour]

private theorem rev_length (x : Sample n) (σ : Tour n) :
    lengthOf x (revTour σ) = lengthOf x σ := by
  apply Fintype.sum_equiv ((Equiv.neg (City n)).trans (Equiv.subRight 1))
  intro p
  simp [revTour, sub_eq_add_neg, dist_comm, add_comm]

private theorem rev_score (x : Sample n) (σ : Tour n) :
    score (revTour σ) x = score σ x := by
  have h : wins (revTour σ) = wins σ := by
    ext y
    simp [wins, rev_length]
  simp [score, h]

private theorem weight_swap (i j k : City n) (x : Sample n) :
    weight i j k x = weight i k j x := by
  unfold weight
  congr 1
  let e : Tour n ≃ Tour n := ⟨revTour, revTour, rev_rev, rev_rev⟩
  apply Fintype.sum_equiv e
  intro σ
  have h₁ : before (revTour σ) i = after σ i := by
    simp [before, after, revTour, sub_eq_add_neg, add_comm]
  have h₂ : after (revTour σ) i = before σ i := by
    simp [before, after, revTour, sub_eq_add_neg, add_comm]
  simp only [show e σ = revTour σ from rfl, h₁, h₂, rev_score, and_comm]

private theorem angle_div {a b : ℂ} (c : ℂ) (hb : b ≠ a) :
    angle a b c = Complex.arg ((c - a) / (b - a)) := by
  have hp : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
  have he : (‖b - a‖ : ℂ) * (direction a b : ℂ) = b - a :=
    Complex.norm_mul_exp_arg_mul_I _
  unfold angle
  rw [← Complex.arg_real_mul ((c - a) / (b - a)) hp]
  congr 1
  rw [← he, ← div_div]
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  simp [Circle.norm_coe]

private theorem angle_swap {a b c : ℂ} (hb : b ≠ a) (hc : c ≠ a)
    (hπ : angle a b c ≠ π) : angle a c b = -angle a b c := by
  rw [angle_div c hb] at hπ
  rw [angle_div c hb, angle_div b hc, ← inv_div, Complex.arg_inv, if_neg hπ]

private theorem avoid (i j k : City n) (t : ℝ) :
    ∀ᵐ x ∂iid (n+3), weight i j k x ≠ 0 → angle (x i) (x j) (x k) ≠ t := by
  have h : (∫⁻ x, term i j k {t} x ∂iid (n+3)) = 0 := by
    rw [term_eq i j k (measurableSet_singleton t)]
    apply setLIntegral_measure_zero
    exact measure_mono_null inter_subset_left (measure_singleton t)
  filter_upwards [(lintegral_eq_zero_iff
    (term_meas i j k (measurableSet_singleton t))).mp h] with x hx
  intro hw he
  apply hw
  simpa [term, he] using hx

private theorem mirror_term (i j k : City n) (B : Set ℝ) :
    (∫⁻ x, term i j k B x ∂iid (n+3)) =
      ∫⁻ x, term i k j ((fun t => -t) ⁻¹' B) x ∂iid (n+3) := by
  apply lintegral_congr_ae
  filter_upwards [avoid i j k 0, avoid i k j 0, avoid i j k π] with x hc hb hp
  have hw := weight_swap i j k x
  by_cases h : weight i j k x = 0
  · simp [term, ← hw, h]
  have h₁ : x j ≠ x i := by
    intro he
    apply hb (hw ▸ h)
    simp [angle, he]
  have h₂ : x k ≠ x i := by
    intro he
    apply hc h
    simp [angle, he]
  have ha := angle_swap h₁ h₂ (hp h)
  by_cases ht : angle (x i) (x j) (x k) ∈ B <;> simp [term, ha, ht, hw]

private theorem mirror (i : City n) {B : Set ℝ} (hB : MeasurableSet B) :
    binProb i B = binProb i ((fun t => -t) ⁻¹' B) := by
  have expand (A : Set ℝ) (hA : MeasurableSet A) :
      binProb i A = ∑ j, ∑ k, ∫⁻ x, term i j k A x ∂iid (n+3) := by
    change (∫⁻ x, ∑ j, ∑ k, term i j k A x ∂iid (n+3)) = _
    rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_fun_sum _
        (fun k _ => term_meas i j k hA))]
    exact Finset.sum_congr rfl fun j _ =>
      lintegral_finsetSum _ (fun k _ => term_meas i j k hA)
  rw [expand B hB, expand _ (hB.preimage measurable_neg), Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mirror_term i j k B

private theorem split_bin (i : City n) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hd : Disjoint A B) :
    binProb i (A ∪ B) = binProb i A + binProb i B := by
  rw [law i (hA.union hB), law i hA, law i hB, union_inter_distrib_right]
  exact lintegral_union (hB.inter measurableSet_Ioo)
    (hd.mono inter_subset_left inter_subset_left)

private theorem halves (i : City n) :
    binProb i (Iio 0) = 1 / 2 ∧ binProb i (Ioi 0) = 1 / 2 := by
  have hsym : binProb i (Iio 0) = binProb i (Ioi 0) := by
    rw [mirror i measurableSet_Iio, show (fun t : ℝ => -t) ⁻¹' Iio 0 = Ioi 0 by
      ext t; simp]
  have hz : binProb i {0} = 0 := by
    rw [law i (measurableSet_singleton 0)]
    apply setLIntegral_measure_zero
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have hp := total i
  have hu : (univ : Set ℝ) = (Iio 0 ∪ Ioi 0) ∪ {0} := by
    ext t
    simp only [mem_univ, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, true_iff]
    rcases lt_trichotomy t 0 with h|h|h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  rw [hu, split_bin i (measurableSet_Iio.union measurableSet_Ioi)
      (measurableSet_singleton _) (by simp),
      split_bin i measurableSet_Iio measurableSet_Ioi
        (Set.disjoint_left.mpr (fun t ha hb => lt_asymm (show t < 0 from ha) (show 0 < t from hb))),
      hz, add_zero, hsym] at hp
  have he : binProb i (Ioi 0) = 1 / 2 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by simp), two_mul]
    exact hp
  exact ⟨hsym.trans he, he⟩

end
end OMA.S_mo_266152_c2

open OMA.S_mo_266152_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_266152_c2.main := by
  intro n i
  exact ⟨total i, dens_meas i, dens_bound i, fun _ hB => law i hB,
    fun _ hB => mirror i hB, halves i⟩
