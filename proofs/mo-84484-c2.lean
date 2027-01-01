import OMAStatements.S_mo_84484_c2

open MeasureTheory Metric OMA.S_mo_84484_c2

private lemma onBox {E : Type} [NormedAddCommGroup E] {g : Plane → E}
    {U : Set Plane} {a : Plane} {R : ℝ} (hu : U ⊆ closedBall a R)
    (hg : Continuous g) : IntegrableOn g U :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall a R)).mono_set hu

private lemma localError {a : Plane} {R M h : ℝ} {f : Plane → ℝ}
    (hm : 0 ≤ M) (hf : SmoothBound a R M f) {U : Set Plane}
    (hu : U ⊆ closedBall a R) (hd : ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ h) :
    |(∫ x in U, f x) - volume.real U * f (center U)| ≤ M * h ^ 2 * volume.real U := by
  have fin : volume U < ⊤ := lt_of_le_of_lt (measure_mono hu) measure_closedBall_lt_top
  by_cases hz : volume.real U = 0
  · simp [setIntegral_measure_zero f ((measureReal_eq_zero_iff fin.ne).mp hz), hz]
  have pos : 0 < volume.real U := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
  let c := center U
  have hc : volume.real U • c = ∫ x in U, x := by
    simp [c, center, smul_smul, hz]
  have hi : IntegrableOn (fun x : Plane => x) U := onBox hu continuous_id
  have diff (b : Plane) : (∫ x in U, x - b) = volume.real U • (c - b) := by
    rw [integral_sub hi (integrableOn_const fin.ne), setIntegral_const, smul_sub, hc]
  have near (b : Plane) (r : ℝ) (hb : ∀ x ∈ U, ‖x - b‖ ≤ r) : ‖c - b‖ ≤ r := by
    have t := norm_setIntegral_le_of_norm_le_const (f := fun x => x - b) fin hb
    rw [diff, norm_smul, Real.norm_eq_abs, abs_of_pos pos, mul_comm r] at t
    exact le_of_mul_le_mul_left t pos
  have ca : c ∈ closedBall a R := by
    rw [mem_closedBall, dist_eq_norm]
    exact near a R fun x hx => by simpa [mem_closedBall, dist_eq_norm] using hu hx
  let L := fderiv ℝ f c
  have err (x : Plane) (hx : x ∈ U) : ‖f x - f c - L (x - c)‖ ≤ M * h ^ 2 := by
    have d : ‖x - c‖ ≤ h := by
      rw [norm_sub_rev]
      exact near x h fun y hy => hd y hy x hx
    have d' : 0 ≤ h := (norm_nonneg _).trans d
    have df : Differentiable ℝ (fderiv ℝ f) :=
      (hf.1.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    have cv := (convex_closedBall a R).inter (convex_closedBall c h)
    have bound : ∀ z ∈ closedBall a R ∩ closedBall c h, ‖fderiv ℝ f z - L‖ ≤ M * h := by
      intro z hz
      exact ((convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => df y) hf.2 ca hz.1).trans
          (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz.2) hm)
    have t := cv.norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => hf.1.differentiable (by norm_num) y) bound
      ⟨ca, mem_closedBall_self d'⟩ ⟨hu hx, by simpa [mem_closedBall, dist_eq_norm] using d⟩
    rw [sq, ← mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left d (mul_nonneg hm d'))
  have sub : IntegrableOn (fun x => x - c) U := onBox hu (continuous_id.sub continuous_const)
  have lin : IntegrableOn (fun x => L (x - c)) U :=
    onBox hu (L.continuous.comp (continuous_id.sub continuous_const))
  have fi := onBox hu hf.1.continuous
  have fc : IntegrableOn (fun _ => f c) U := integrableOn_const fin.ne
  have t := norm_setIntegral_le_of_norm_le_const
    (f := fun x => f x - f c - L (x - c)) fin err
  rw [integral_sub (f := fun x => f x - f c) (fi.sub fc) lin, integral_sub fi fc, setIntegral_const,
    L.integral_comp_comm sub, diff, sub_self, smul_zero, map_zero, sub_zero,
    Real.norm_eq_abs, smul_eq_mul] at t
  exact t

private lemma meshError {S : Set Plane} {a : Plane} {R M h : ℝ} {N : ℕ}
    {T : Fin N → Set Plane} (hs : S ⊆ ball a R) (hm : 0 ≤ M)
    (ht : Mesh S N h T) (f : Plane → ℝ) (hf : SmoothBound a R M f) :
    |(∫ x in S, f x) - rule T f| ≤ M * h ^ 2 * volume.real S := by
  have sub (i) : T i ⊆ closedBall a R :=
    (Set.subset_iUnion T i).trans (ht.2.2.1 ▸ hs.trans ball_subset_closedBall)
  have split (g : Plane → ℝ) (hg : Continuous g) :
      (∫ x in S, g x) = ∑ i, ∫ x in T i, g x := by
    simpa [ht.2.2.1] using integral_biUnion_finset (s := T) Finset.univ
      (fun i _ => ht.1 i) (fun i _ j _ hij => ht.2.1 i j hij)
      (fun i _ => onBox (sub i) hg)
  have area := split (fun _ => 1) continuous_const
  simp only [setIntegral_const, smul_eq_mul, mul_one] at area
  rw [split f hf.1.continuous, rule, ← Finset.sum_sub_distrib, area, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    localError hm hf (sub i) (ht.2.2.2 i))

private lemma grid {S : Set Plane} {a : Plane} {R : ℝ}
    (ms : MeasurableSet S) (hs : S ⊆ ball a R) (hr : 0 < R)
    (n : ℕ) (hn : 0 < n) :
    ∃ T, Mesh S (n * n) (2 * R / n) T := by
  let w : ℝ := 2 * R / n
  have hw : 0 < w := by unfold w; positivity
  have wn : (n : ℝ) * w = 2 * R := by unfold w; field_simp
  let k (x b : ℝ) := ⌊(x - b + R) / w⌋₊
  have rangeK (x b : ℝ) (hx : |x - b| < R) : k x b < n := by
    obtain ⟨l,u⟩ := abs_lt.mp hx
    exact (Nat.floor_lt (div_nonneg (by linarith : 0 ≤ x - b + R) hw.le)).mpr
      ((div_lt_iff₀ hw).mpr (by linarith))
  have limits (x b : ℝ) (hx : |x - b| < R) :
      (k x b : ℝ) * w ≤ x - b + R ∧ x - b + R < ((k x b : ℝ) + 1) * w := by
    have lo := (abs_lt.mp hx).1
    exact ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (by linarith) hw.le)),
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩
  have close (x y b : ℝ) (hx : |x - b| < R) (hy : |y - b| < R)
      (he : k x b = k y b) : |x - y| ≤ w := by
    have tx := limits x b hx
    rw [he] at tx
    have ty := limits y b hy
    apply abs_le.mpr
    constructor <;> linarith
  have coords (x : Plane) (hx : x ∈ S) :
      |x.1 - a.1| < R ∧ |x.2 - a.2| < R := by
    simpa [mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs] using hs hx
  let e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let T (i : Fin (n * n)) := S ∩
    ({x : Plane | k x.1 a.1 = (e i).1.val} ∩ {x : Plane | k x.2 a.2 = (e i).2.val})
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro i
    apply ms.inter
    apply MeasurableSet.inter <;> apply measurableSet_eq_fun _ measurable_const <;>
      unfold k <;> fun_prop
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (e.injective (Prod.ext (Fin.ext (hi.2.1.symm.trans hj.2.1))
      (Fin.ext (hi.2.2.symm.trans hj.2.2))))
  · ext x
    rw [Set.mem_iUnion]
    refine ⟨fun ⟨i,hi⟩ => hi.1, fun hx => ?_⟩
    let z : Fin n × Fin n := (⟨_, rangeK _ _ (coords x hx).1⟩, ⟨_, rangeK _ _ (coords x hx).2⟩)
    refine ⟨e.symm z, hx, ?_⟩
    simp [z]
  · intro i x hx y hy
    rw [Prod.norm_def]
    exact max_le (close _ _ _ (coords x hx.1).1 (coords y hy.1).1 (hx.2.1.trans hy.2.1.symm))
      (close _ _ _ (coords x hx.1).2 (coords y hy.1).2 (hx.2.2.trans hy.2.2.symm))

theorem OMA.solution : type_of% @OMA.S_mo_84484_c2.main := by
  intro S a R M ms hs hr hm
  refine ⟨fun _ _ _ ht => meshError hs hm ht, ?_⟩
  intro ε he
  let q := 4 * R ^ 2 * M * volume.real S / ε
  have hq : 0 ≤ q := by unfold q; positivity
  let n := ⌊Real.sqrt q⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have lo : Real.sqrt q ≤ (n : ℝ) := by
    simpa [n] using (Nat.lt_floor_add_one (Real.sqrt q)).le
  have hi : (n : ℝ) ≤ Real.sqrt q + 1 := by
    unfold n
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (Real.sqrt_nonneg _)) _
  obtain ⟨T, ht⟩ := grid ms hs hr n hn
  refine ⟨n * n, T, ?_, ?_⟩
  · rw [Nat.cast_mul]
    have upper : (n : ℝ) ^ 2 ≤ 2 + 2 * q := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n) hi 2, Real.sq_sqrt hq,
        sq_nonneg (Real.sqrt q - 1)]
    unfold q at upper
    convert upper using 1 <;> ring
  · intro f hf
    refine (meshError hs hm ht f hf).trans ?_
    have low : q ≤ (n : ℝ) ^ 2 := by
      simpa [Real.sq_sqrt hq] using pow_le_pow_left₀ (Real.sqrt_nonneg q) lo 2
    have key := (div_le_iff₀ he).mp low
    field_simp
    nlinarith
