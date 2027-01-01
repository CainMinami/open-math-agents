import OMAStatements.S_mo_250304_c2
open MeasureTheory Set Matrix Filter
open scoped InnerProductSpace Matrix ENNReal NNReal Topology
open OMA.S_mo_250304_c2

namespace StiefelOpt

/- The two one-sided limits of the tail at the quantile. -/
private theorem quantile {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) (hp' : p < μ.real univ) :
    ∃ t : ℝ, μ.real {x | t < f x} ≤ p ∧ p ≤ μ.real {x | t ≤ f x} := by
  let S := fun r : ℝ => {x | r < f x}
  have hm : Antitone S := fun _ _ h _ hx => lt_of_le_of_lt h hx
  have hs (r) : MeasurableSet (S r) := measurableSet_lt measurable_const hf
  let q := ENNReal.ofReal p
  let B := {r | q < μ (S r)}
  have hn : B.Nonempty := by
    have hu : (⋃ r, S r) = univ := by
      ext x
      simp [S, exists_lt]
    have h : q < μ univ :=
      (ENNReal.ofReal_lt_iff_lt_toReal hp.le (measure_ne_top μ _)).mpr hp'
    rw [← hu, hm.measure_iUnion] at h
    exact lt_iSup_iff.mp h
  have hb : BddAbove B := by
    have hi : (⋂ r, S r) = ∅ := by
      ext x
      simp only [mem_iInter, S, mem_ofPred_eq, notMem_empty, iff_false]
      exact fun h => (lt_irrefl _) (h (f x))
    have h : μ (⋂ r, S r) < q := by
      rw [hi, measure_empty]
      exact ENNReal.ofReal_pos.mpr hp
    rw [hm.measure_iInter (fun r => (hs r).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩] at h
    obtain ⟨r, hr⟩ := iInf_lt_iff.mp h
    exact ⟨r, fun b hb => le_of_not_gt fun hbr =>
      (not_lt_of_ge (measure_mono (hm hbr.le))) (hr.trans hb)⟩
  let t := sSup B
  refine ⟨t, ?_, ?_⟩
  · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hp.le).mp
    have he : {x | t < f x} = ⋃ r : Ioi t, S r := by
      ext x
      simp only [mem_iUnion, S, mem_ofPred_eq]
      exact ⟨fun h => by
        obtain ⟨r, h₁, h₂⟩ := exists_between h
        exact ⟨⟨r, h₁⟩, h₂⟩, fun ⟨r, hr⟩ => r.property.trans hr⟩
    have ha : Antitone (fun r : Ioi t => S r) := fun _ _ h => hm h
    rw [he, ha.measure_iUnion]
    exact iSup_le fun r => le_of_not_gt fun hr => (not_le.mpr r.property) (le_csSup hb hr)
  · apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
    have he : {x | t ≤ f x} = ⋂ r : Iio t, S r := by
      ext x
      simp only [mem_iInter, S, mem_ofPred_eq]
      refine ⟨fun h r => lt_of_lt_of_le r.property h, fun h => le_of_not_gt fun hx => ?_⟩
      obtain ⟨r, h₁, h₂⟩ := exists_between hx
      exact (not_lt.mpr h₁.le) (h ⟨r, h₂⟩)
    have ha : Antitone (fun r : Iio t => S r) := fun _ _ h => hm h
    rw [he, ha.measure_iInter (fun r => (hs r).nullMeasurableSet)
      ⟨⟨t - 1, by simp⟩, measure_ne_top μ _⟩]
    apply le_iInf
    intro r
    obtain ⟨b, hb, hr⟩ := exists_lt_of_lt_csSup hn r.property
    exact le_trans (le_of_lt hb) (measure_mono (hm hr.le))

variable {d k : ℕ}

private theorem code_meas : Measurable (code : Frame d k → ℝ) :=
  Real.continuous_arctan.measurable.comp
    ((measurable_embeddingReal _).comp measurable_subtype_coe)

private theorem fill (ν : Measure (Frame d k)) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ ν.real univ) :
    ∃ c, ν.real {u | code u < c} = r := by
  rcases hr.eq_or_lt with e | h
  · refine ⟨-(Real.pi / 2), ?_⟩
    have he : {u : Frame d k | code u < -(Real.pi / 2)} = ∅ :=
      eq_empty_of_forall_notMem fun u hu =>
        (not_lt.mpr (Real.neg_pi_div_two_lt_arctan _).le) hu
    rw [he, measureReal_empty, e]
  rcases hr'.eq_or_lt with e | h'
  · refine ⟨Real.pi / 2, ?_⟩
    have he : {u : Frame d k | code u < Real.pi / 2} = univ :=
      eq_univ_of_forall fun u => Real.arctan_lt_pi_div_two _
    rw [he, e]
  obtain ⟨t, ht, ht'⟩ := quantile ν code_meas.neg h h'
  change ν.real {u | t < -code u} ≤ r at ht
  change r ≤ ν.real {u | t ≤ -code u} at ht'
  have e₁ (x : ℝ) : t < -x ↔ x < -t := by constructor <;> intro <;> linarith
  have e₂ (x : ℝ) : t ≤ -x ↔ x ≤ -t := by constructor <;> intro <;> linarith
  simp only [e₁, e₂] at ht ht'
  refine ⟨-t, le_antisymm ht ?_⟩
  have hz : {u : Frame d k | code u = -t}.Subsingleton := by
    intro u hu v hv
    exact Subtype.ext ((measurableEmbedding_embeddingReal _).injective
      (Real.arctan_injective ((show code u = -t from hu).trans (Eq.symm hv))))
  have he : {u : Frame d k | code u ≤ -t} =
      {u | code u < -t} ∪ {u | code u = -t} := by
    ext x
    change code x ≤ -t ↔ code x < -t ∨ code x = -t
    exact le_iff_lt_or_eq
  rw [he] at ht'
  have hle := ht'.trans (measureReal_union_le _ _)
  rwa [(measureReal_eq_zero_iff).mpr (hz.measure_zero ν), add_zero] at hle

private theorem proj_cont : Continuous (proj : Frame d k → Coeff d) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d × Fin d => ℝ)).comp
    (f := fun u : Frame d k => fun ij : Fin d × Fin d => (mat u * (mat u)ᵀ) ij.1 ij.2) ?_
  apply continuous_pi
  intro ij
  simp only [mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have he (i : Fin d) (j : Fin k) : Continuous (fun u : Frame d k => u.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact continuous_finsetSum _ fun j _ => (he ij.1 j).mul (he ij.2 j)

private theorem score_meas (a : Coeff d) :
    Measurable (score a : Frame d k → ℝ) :=
  (continuous_const.inner proj_cont).measurable

private theorem cap_meas (a : Coeff d) (t c : ℝ) :
    MeasurableSet (cap (k := k) a t c) :=
  (measurableSet_lt measurable_const (score_meas a)).union
    ((measurableSet_eq_fun (score_meas a) measurable_const).inter
      (measurableSet_lt code_meas measurable_const))

private theorem overlap (u v : Frame d k) :
    (∑ i : Fin k, ∑ j : Fin k, ((mat u)ᵀ * mat v) i j ^ 2) =
      ⟪proj u, proj v⟫_ℝ := by
  let U := mat u
  let V := mat v
  calc
    _ = ((Uᵀ * V) * (Uᵀ * V)ᵀ).trace := by
      simp [U, V, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq, Matrix.transpose_apply,
        -Matrix.transpose_mul]
    _ = ((V * Vᵀ) * (U * Uᵀ)ᵀ).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      simp [proj, U, V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        -Matrix.transpose_mul]

private theorem proj_norm (u : Frame d k) : ‖proj u‖ ^ 2 = (k : ℝ) := by
  have hu : (mat u)ᵀ * mat u = 1 := u.property
  rw [← real_inner_self_eq_norm_sq, ← overlap, hu]
  simp [Matrix.one_apply]

variable (μ : Measure (Frame d k)) [IsProbabilityMeasure μ]

/- An atom would give positive mass to uncountably many level sets of
the first column's inner product with a fixed unit vector. -/
private theorem no_atoms (hk : 0 < k) (hd : k < d) (hμ : uniform μ) :
    NullSingletonClass μ := by
  constructor
  intro u
  let j : Fin k := ⟨0, hk⟩
  let x := cols u j
  have hx : ‖x‖ = 1 := by
    have h : ⟪x, x⟫_ℝ = 1 := by
      have h' := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j j) u.property
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [x, cols, dotProduct, Matrix.mul_apply] using h'
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x]
  have hcol : Continuous (fun v : Frame d k => cols v j) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (f := fun v : Frame d k => fun i => v.val i j) ?_
    exact continuous_pi fun i =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  let f := fun y : Vec d => ⟪x, y⟫_ℝ
  have hf : Continuous f := continuous_const.inner continuous_id
  have hc := Measure.countable_meas_level_set_pos (μ := μ) (hf.comp hcol).measurable
  by_contra hne
  have hdim : 1 < Module.rank ℝ (Vec d) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    omega
  have hs := (isConnected_sphere hdim (0 : Vec d) (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected
  have h₁ : -x ∈ Metric.sphere (0 : Vec d) 1 := by simp [hx]
  have h₂ : x ∈ Metric.sphere (0 : Vec d) 1 := by simp [hx]
  have hr := hs.intermediate_value h₁ h₂ hf.continuousOn
  have hcnt : (Icc (f (-x)) (f x)).Countable := by
    apply hc.mono
    intro t ht
    obtain ⟨y, hy, he⟩ := hr ht
    have hxy : ‖x‖ = ‖y‖ := by simpa [Metric.mem_sphere, hx, eq_comm] using hy
    let Q := Submodule.reflection (ℝ ∙ (x - y))ᗮ
    let B := {z : Fin k → Vec d | f (z j) = t}
    have hb : MeasurableSet B :=
      measurableSet_eq_fun (hf.comp (continuous_apply j)).measurable measurable_const
    change 0 < μ {v | cols v ∈ B}
    rw [← hμ Q B hb]
    apply lt_of_lt_of_le (pos_of_ne_zero hne)
    apply measure_mono
    apply singleton_subset_iff.mpr
    change f (Q x) = t
    exact (congrArg f (Submodule.reflection_sub hxy)).trans he
  have hzero := hcnt.measure_zero volume
  rw [Real.volume_Icc] at hzero
  norm_num [f, inner_neg_right, real_inner_self_eq_norm_sq, hx] at hzero

private theorem proj_int : Integrable proj μ := by
  refine (integrable_const ((k : ℝ) + 1)).mono' proj_cont.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  nlinarith [proj_norm u, sq_nonneg (‖proj u‖ - 1)]

private theorem cap_exists [NullSingletonClass μ] {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (a : Coeff d) : ∃ t c, μ.real (cap a t c) = p := by
  obtain ⟨t, ht, ht'⟩ := quantile μ (score_meas a) hp (by simpa using hp')
  let H := {u : Frame d k | t < score a u}
  let L := {u : Frame d k | score a u = t}
  have hL : MeasurableSet L := measurableSet_eq_fun (score_meas a) measurable_const
  have he : {u : Frame d k | t ≤ score a u} = H ∪ L := by
    ext x
    change t ≤ score a x ↔ t < score a x ∨ score a x = t
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  rw [he] at ht'
  obtain ⟨c, hc⟩ := fill (μ.restrict L) (p - μ.real H) (sub_nonneg.mpr ht) (by
    rw [measureReal_restrict_apply_univ]
    exact sub_le_iff_le_add'.mpr (ht'.trans (measureReal_union_le H L)))
  rw [measureReal_restrict_apply (measurableSet_lt code_meas measurable_const),
    inter_comm] at hc
  have hd : Disjoint H (L ∩ {u | code u < c}) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    exact (ne_of_lt hu) (Eq.symm hv.1)
  refine ⟨t, c, ?_⟩
  change μ.real (H ∪ (L ∩ {u | code u < c})) = p
  rw [measureReal_union hd (hL.inter (measurableSet_lt code_meas measurable_const)), hc]
  ring

private noncomputable def moment (s : Set (Frame d k)) : Coeff d :=
  ∫ u in s, proj u ∂μ

private theorem energy (s : Set (Frame d k)) :
    conditionalOverlap μ s = ‖moment μ s‖ ^ 2 / μ.real s ^ 2 := by
  have hi : Integrable proj (μ.restrict s) := (proj_int μ).integrableOn
  unfold conditionalOverlap moment
  simp_rw [overlap, integral_inner hi]
  have hcomm (u : Frame d k) :
      ⟪proj u, ∫ v in s, proj v ∂μ⟫_ℝ = ⟪∫ v in s, proj v ∂μ, proj u⟫_ℝ :=
    real_inner_comm _ _
  simp_rw [hcomm, integral_inner hi, real_inner_self_eq_norm_sq]

/- A quantile cap makes the integral of the positive part exact. -/
private theorem indicator_integral (a : Coeff d) (t : ℝ)
    {s : Set (Frame d k)} (hs : MeasurableSet s) :
    (∫ u, s.indicator (fun v => score a v - t) u ∂μ) =
      ⟪a, moment μ s⟫_ℝ - μ.real s * t := by
  have hi : Integrable proj (μ.restrict s) := (proj_int μ).integrableOn
  unfold score
  rw [integral_indicator hs, integral_sub (hi.const_inner a) (integrable_const t),
    setIntegral_const, smul_eq_mul]
  exact congrArg (· - μ.real s * t) (integral_inner hi a)

private theorem dual_bound (a : Coeff d) (t : ℝ)
    {s : Set (Frame d k)} (hs : MeasurableSet s) :
    2 * ⟪a, moment μ s⟫_ℝ - ‖a‖ ^ 2 ≤
    2 * (μ.real s * t + ∫ u, max (score a u - t) 0 ∂μ) - ‖a‖ ^ 2 := by
  have hi : Integrable (fun u => score a u - t) μ :=
    ((proj_int μ).const_inner a).sub (integrable_const t)
  have h : (∫ u, s.indicator (fun v => score a v - t) u ∂μ) ≤
      ∫ u, max (score a u - t) 0 ∂μ := by
    refine integral_mono (hi.indicator hs) (hi.sup (integrable_const (0 : ℝ))) ?_
    intro u
    by_cases hu : u ∈ s
    · rw [indicator_of_mem hu]
      exact le_max_left _ _
    · rw [indicator_of_notMem hu]
      exact le_max_right _ _
  rw [indicator_integral μ a t hs] at h
  linarith

private theorem lower (a : Coeff d) {s : Set (Frame d k)} (hs : MeasurableSet s) :
    2 * ⟪a, moment μ s⟫_ℝ - ‖a‖ ^ 2 ≤ profile μ (μ.real s) a :=
  le_ciInf (fun t => dual_bound μ a t hs)

private theorem upper (a : Coeff d) (t c : ℝ) :
    profile μ (μ.real (cap a t c)) a ≤
      2 * ⟪a, moment μ (cap a t c)⟫_ℝ - ‖a‖ ^ 2 := by
  let s : Set (Frame d k) := cap a t c
  have hs : MeasurableSet s := cap_meas a t c
  have he : (fun u : Frame d k => max (score a u - t) 0) =
      s.indicator (fun u => score a u - t) := by
    funext u
    by_cases hu : u ∈ s
    · rw [indicator_of_mem hu]
      apply max_eq_left
      apply sub_nonneg.mpr
      rcases hu with hu | hu
      · exact le_of_lt hu
      · exact le_of_eq (Eq.symm hu.1)
    · rw [indicator_of_notMem hu]
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h => hu (Or.inl h)))
  unfold profile
  refine (ciInf_le ⟨_, forall_mem_range.mpr (fun r => dual_bound μ a r hs)⟩ t).trans ?_
  rw [he, indicator_integral μ a t hs]
  change 2 * (μ.real s * t + (⟪a, moment μ s⟫_ℝ - μ.real s * t)) - ‖a‖ ^ 2 ≤
    2 * ⟪a, moment μ s⟫_ℝ - ‖a‖ ^ 2
  exact le_of_eq (by ring)

private theorem moment_bound {s : Set (Frame d k)} (hs : μ.real s ≤ 1) :
    ‖moment μ s‖ ≤ (k : ℝ) + 1 := by
  calc
    _ ≤ ∫ u in s, ‖proj u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _u in s, ((k : ℝ) + 1) ∂μ := by
      refine integral_mono (proj_int μ).norm.integrableOn (integrable_const _) fun u => ?_
      nlinarith [proj_norm u, sq_nonneg (‖proj u‖ - 1)]
    _ ≤ (k : ℝ) + 1 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) hs

variable [NullSingletonClass μ] {p : ℝ}

/- Adding the squared norm to the profile gives twice the support function
of the moment set. Its variation is controlled by the moment bound. -/
private theorem variation (hp : 0 < p) (hp' : p < 1) (a b : Coeff d) :
    profile μ p a + ‖a‖ ^ 2 - (profile μ p b + ‖b‖ ^ 2) ≤
      2 * ((k : ℝ) + 1) * ‖a - b‖ := by
  obtain ⟨t, c, h⟩ := cap_exists μ hp hp' a
  have hu := upper μ a t c
  have hl := lower μ b (cap_meas a t c)
  rw [h] at hu hl
  have hb := moment_bound μ (h.le.trans hp'.le)
  have hi := (real_inner_le_norm (a - b) (moment μ (cap a t c))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [inner_sub_left] at hi
  linarith

private theorem profile_cont (hp : 0 < p) (hp' : p < 1) : Continuous (profile μ p) := by
  let g := fun a => profile μ p a + ‖a‖ ^ 2
  have hg : LipschitzWith (2 * ((k : ℝ≥0) + 1)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, dist_eq_norm]
    push_cast
    apply abs_sub_le_iff.mpr
    exact ⟨variation μ hp hp' a b, by rw [norm_sub_rev]; exact variation μ hp hp' b a⟩
  have he : profile μ p = fun a => g a - ‖a‖ ^ 2 := by
    ext a
    simp [g]
  rw [he]
  exact hg.continuous.sub (continuous_norm.pow 2)

private theorem search (hp : 0 < p) (hp' : p < 1) (D : ℕ → Coeff d) (hd : DenseRange D) :
    (∃ a, limitOfSearch μ p D a) ∧
    ∀ a, limitOfSearch μ p D a → IsMaxOn (profile μ p) univ a := by
  let R := runningBest μ p D
  have step (n : ℕ) : profile μ p (R (n+1)) =
      max (profile μ p (R n)) (profile μ p (D n)) := by
    unfold R
    rw [runningBest]
    split
    · exact (max_eq_right (le_of_lt ‹_›)).symm
    · exact (max_eq_left (le_of_not_gt ‹_›)).symm
  have hm : Monotone (fun n => profile μ p (R n)) :=
    monotone_nat_of_le_succ fun n => (le_max_left _ _).trans_eq (step n).symm
  constructor
  · have hzero : 0 ≤ profile μ p (R 0) := by
      obtain ⟨t, c, h⟩ := cap_exists μ hp hp' 0
      have hl := lower μ 0 (cap_meas 0 t c)
      rw [h] at hl
      simpa [R, runningBest] using hl
    have hb (n : ℕ) : R n ∈ Metric.closedBall 0 (2 * ((k : ℝ) + 1)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpos : 0 ≤ profile μ p (R n) := hzero.trans (hm (Nat.zero_le n))
      have h := variation μ hp hp' (R n) 0
      have h₀ : profile μ p 0 ≤ 0 := by
        obtain ⟨t, c, ht⟩ := cap_exists μ hp hp' 0
        have hu := upper μ 0 t c
        rw [ht] at hu
        simpa using hu
      rw [sub_zero, norm_zero] at h
      by_contra! hlarge
      nlinarith [mul_pos (sub_pos.mpr hlarge) (show 0 < ‖R n‖ by linarith)]
    obtain ⟨a, _, h⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
    exact ⟨a, h⟩
  · rintro a ⟨φ, hφ, ha⟩ b _
    have hc := profile_cont μ hp hp'
    refine hd.induction_on (p := fun x => profile μ p x ≤ profile μ p a) b
      (isClosed_le hc continuous_const) ?_
    intro n
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp ha)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with m hm'
    exact (le_max_right _ _).trans ((step n).symm.le.trans (hm hm'))

end StiefelOpt

open StiefelOpt

theorem OMA.solution : type_of% @OMA.S_mo_250304_c2.main := by
  intro d k hk hd μ hprob hμ p hp hp'
  let := no_atoms μ hk hd hμ
  refine ⟨search μ hp hp', ?_, fun a ha => ⟨cap_exists μ hp hp' a, ?_⟩⟩
  · obtain ⟨⟨a, h⟩, hm⟩ := search μ hp hp' _ (TopologicalSpace.denseRange_denseSeq (Coeff d))
    exact ⟨a, hm a h⟩
  intro t c h
  refine ⟨cap_meas a t c, ?_⟩
  intro s hs hmass
  have hl := lower μ (moment μ s) hs
  rw [hmass, real_inner_self_eq_norm_sq] at hl
  have hu := upper μ a t c
  rw [h] at hu
  have hm : profile μ p (moment μ s) ≤ profile μ p a := ha (mem_univ _)
  rw [energy, energy, hmass, h]
  apply div_le_div_of_nonneg_right _ (sq_nonneg p)
  linarith [norm_sub_sq_real a (moment μ (cap a t c)), sq_nonneg ‖a - moment μ (cap a t c)‖]

