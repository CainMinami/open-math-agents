import OMAStatements.S_mo_478650_c2

noncomputable section
open MeasureTheory Filter Set OMA.S_mo_478650_c2 InnerProductSpace
open scoped Topology InnerProductSpace RealInnerProductSpace

namespace GaussianBasis

def g (x : ℝ) := Real.exp (-(x^2) / 2)
def K (x y : ℝ) := g (x + y)

lemma pos (x : ℝ) : 0 < g x := Real.exp_pos _

lemma bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    K x y ≤ g x * g y := by
  unfold K g
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith

lemma gLp : MemLp g 2 μ := by
  apply (memLp_two_iff_integrable_sq (by unfold g; fun_prop)).mpr
  have he : (fun x => g x ^ 2) = (fun x : ℝ => Real.exp (-1 * x ^ 2)) := by
    funext x
    unfold g
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn

lemma aePos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi

lemma rowLp (x : ℝ) (hx : 0 < x) : MemLp (K x) 2 μ := by
  refine (gLp.const_mul (g x)).mono (by unfold K g; fun_prop) ?_
  filter_upwards [aePos] with y hy
  rw [K, Real.norm_of_nonneg (pos _).le, Real.norm_of_nonneg (mul_pos (pos _) (pos _)).le]
  exact bound hx hy

def G : H := gLp.toLp g

def row (x : ℝ) (hx : 0 < x) : H := (rowLp x hx).toLp (K x)

lemma rowBound (x : ℝ) (hx : 0 < x) : ‖row x hx‖ ≤ g x * ‖G‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [aePos, (rowLp x hx).coeFn_toLp, gLp.coeFn_toLp] with y hy h1 h2
  change ‖(rowLp x hx).toLp _ y‖ ≤ _ * ‖gLp.toLp _ y‖
  rw [h1, h2, K, Real.norm_of_nonneg (pos _).le, Real.norm_of_nonneg (pos _).le]
  exact bound hx hy

lemma evalRow (f : H) (x : ℝ) (hx : 0 < x) :
    transform f x = ⟪f, row x hx⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(rowLp x hx).coeFn_toLp] with y hy
  rw [RCLike.inner_apply, conj_trivial, row, hy]
  rfl

lemma transBound (f : H) (x : ℝ) (hx : 0 < x) :
    ‖transform f x‖ ≤ (‖f‖ * ‖G‖) * g x := by
  rw [evalRow f x hx]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (rowBound x hx) (norm_nonneg f)).trans_eq (by ring))

lemma transLp (f : H) : MemLp (transform f) 2 μ := by
  refine (gLp.const_mul (‖f‖ * ‖G‖)).mono ?_ ?_
  · have h : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2 * f z.2) :=
      (show Continuous (fun z : ℝ × ℝ => K z.1 z.2) by unfold K g; fun_prop).stronglyMeasurable.mul
        ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
    exact h.integral_prod_right' (ν := μ) |>.aestronglyMeasurable
  · filter_upwards [aePos] with x hx
    exact (transBound f x hx).trans (Real.le_norm_self _)

def op : H →ₗ[ℝ] H where
  toFun f := (transLp f).toLp (transform f)
  map_add' f h := by
    apply Lp.ext
    refine (transLp _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [aePos, (transLp f).coeFn_toLp, (transLp h).coeFn_toLp] with x hx hf hh
    simp only [Pi.add_apply, hf, hh, evalRow _ x hx, inner_add_left]
  map_smul' c f := by
    apply Lp.ext
    refine (transLp _).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
    filter_upwards [aePos, (transLp f).coeFn_toLp] with x hx hf
    simp [hf, evalRow _ x hx, inner_smul_left]

lemma op_ae (f : H) : ⇑(op f) =ᵐ[μ] transform f := (transLp f).coeFn_toLp

/- 用可分 Hilbert 空间上的序列版 Banach–Alaoglu 定理抽取弱收敛子列。 -/
lemma weakSubseq (f : ℕ → H) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ v : H, ‖v‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ w : H, Tendsto (fun n => ⟪f (φ n), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let d := toDual ℝ H
  let F : ℕ → WeakDual ℝ H := fun n => StrongDual.toWeakDual (d (f n))
  have hF : ∀ n, F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1 := by
    intro n
    change d (f n) ∈ Metric.closedBall 0 1
    simpa [Metric.mem_closedBall] using hf n
  obtain ⟨l, hl, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 1 hF
  obtain ⟨v, hv⟩ := d.surjective (WeakDual.toStrongDual l)
  change WeakDual.toStrongDual l ∈ Metric.closedBall 0 1 at hl
  rw [← hv] at hl
  refine ⟨v, by simpa [Metric.mem_closedBall] using hl, φ, hφ, fun w => ?_⟩
  change Tendsto (fun n => F (φ n) w) atTop (𝓝 (d v w))
  rw [hv]
  exact ((WeakDual.eval_continuous w).tendsto l).comp ht

lemma opSq (f : H) : ‖op f‖ ^ 2 = ∫ x, (transform f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [op_ae f] with x h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

lemma strongLimit (f : ℕ → H) (v : H) (hf : ∀ n, ‖f n‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ht : ∀ w : H, Tendsto (fun n => ⟪f n, w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ)) :
    Tendsto (fun n => op (f n)) atTop (𝓝 (op v)) := by
  let b := fun x => (2 * ‖G‖) * g x
  have hb : MemLp b 2 μ := gLp.const_mul _
  have h : Tendsto (fun n => ∫ x, (transform (f n - v) x)^2 ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => b x ^ 2)
    · exact fun n => ((transLp (f n - v)).1.aemeasurable.pow_const 2).aestronglyMeasurable
    · exact (memLp_two_iff_integrable_sq hb.1).mp hb
    · intro n
      filter_upwards [aePos] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (transBound _ x hx).trans ?_
      have hd : ‖f n - v‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hf n])
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (pos _).le
    · filter_upwards [aePos] with x hx
      simp only [evalRow _ x hx, inner_sub_left]
      simpa using ((ht (row x hx)).sub_const ⟪v, row x hx⟫_ℝ).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [integral_zero, ← opSq, map_sub] at h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

lemma compact : IsCompactOperator op := by
  rw [isCompactOperator_iff_image_closedBall_subset_compact op one_pos]
  refine ⟨_, isCompact_iff_isSeqCompact.mpr ?_, Subset.rfl⟩
  intro s hs
  choose f hf he using hs
  have hb : ∀ n, ‖f n‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hf
  obtain ⟨v, hv, φ, hφ, ht⟩ := weakSubseq f hb
  refine ⟨op v, ⟨v, by simpa [Metric.mem_closedBall] using hv, rfl⟩, φ, hφ, ?_⟩
  simpa only [Function.comp_def, he] using strongLimit (f ∘ φ) v (fun n => hb (φ n)) hv ht

lemma symmetric : op.IsSymmetric := by
  intro f h
  have hi : Integrable (Function.uncurry (fun x y => h x * (K x y * f y))) (μ.prod μ) := by
    refine (((Lp.memLp h).integrable_mul gLp).mul_prod
      (gLp.integrable_mul (Lp.memLp f))).mono ?_ ?_
    · have hh : StronglyMeasurable (fun z : ℝ × ℝ => h z.1) := (Lp.stronglyMeasurable h).comp_measurable (measurable_fst (β := ℝ))
      have hf : StronglyMeasurable (fun z : ℝ × ℝ => f z.2) := (Lp.stronglyMeasurable f).comp_measurable (measurable_snd (α := ℝ))
      have hk : Continuous (fun z : ℝ × ℝ => K z.1 z.2) := by unfold K g; fun_prop
      exact (hh.mul (hk.stronglyMeasurable.mul hf)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae aePos,
        Measure.quasiMeasurePreserving_snd.ae aePos] with z hx hy
      simp only [Function.uncurry, Pi.mul_apply, norm_mul]
      rw [mul_assoc, ← mul_assoc ‖g z.1‖, ← norm_mul (g z.1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by rw [K, Real.norm_of_nonneg (pos _).le,
                Real.norm_of_nonneg (mul_pos (pos _) (pos _)).le]; exact bound hx hy)
        (norm_nonneg _)) (norm_nonneg _)
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [op_ae f] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, transform, ← integral_const_mul]
    rfl
  · apply integral_congr_ae
    filter_upwards [op_ae h] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy, transform, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    unfold K g
    rw [add_comm x y]
    ring

open Module.End
variable {T : H →L[ℝ] H} {u : ℕ → H}

/- 移位算子在稠密序列上的像张成的空间，其正交补正好是相应的特征空间。 -/
lemma complement (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u) (a : ℝ) :
    (⨆ m, trial T u a m).topologicalClosureᗮ = eigenspace T.toLinearMap a := by
  rw [Submodule.orthogonal_closure]
  ext v
  rw [Submodule.mem_orthogonal', mem_eigenspace_iff]
  have shift (w : H) : ⟪v, T w - a • w⟫_ℝ = ⟪T v - a • v, w⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left, inner_smul_right, real_inner_smul_left]
    exact congrArg (fun t => t - a * ⟪v, w⟫_ℝ) (hs v w).symm
  constructor
  · intro hv
    have hz (w : H) : ⟪T v - a • v, w⟫_ℝ = 0 := by
      refine hu.induction_on (p := fun z => ⟪T v - a • v, z⟫_ℝ = 0) w
        (isClosed_eq (by fun_prop) continuous_const) ?_
      intro j
      rw [← shift]
      apply hv
      exact le_iSup (trial T u a) (j+1) (Submodule.subset_span
        ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hz _))
  · intro hv
    have hle : (⨆ m, trial T u a m) ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      refine iSup_le fun m => Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change ⟪v, T (u j) - a • u j⟫_ℝ = 0
      change T v = a • v at hv
      rw [shift, hv, sub_self, inner_zero_left]
    exact fun _ hw => hle hw

lemma projection (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u) (a : ℝ) :
    ∃ P : H →L[ℝ] H, (∀ v, P v ∈ eigenspace T.toLinearMap a) ∧
      (∀ v ∈ eigenspace T.toLinearMap a, P v = v) ∧
      ∀ n, Tendsto (approx T u a n) atTop (𝓝 (P (u n))) := by
  let V := trial T u a
  have hmono : Monotone V := by
    intro i j hij
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k, k.isLt.trans_le hij⟩, rfl⟩
  have hf (m : ℕ) : FiniteDimensional ℝ (V m) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hc (m : ℕ) : CompleteSpace (V m) := FiniteDimensional.complete ℝ _
  let W := (⨆ m, V m).topologicalClosure
  have hw : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have he : Wᗮ = eigenspace T.toLinearMap a := complement hs hu a
  refine ⟨Wᗮ.starProjection, ?_, ?_, ?_⟩
  · intro v
    rw [← he]
    exact Submodule.starProjection_apply_mem _ _
  · intro v hv
    exact Submodule.starProjection_eq_self_iff.mpr (he.symm ▸ hv)
  · intro n
    rw [Submodule.starProjection_orthogonal_val]
    exact tendsto_const_nhds.sub (Submodule.starProjection_tendsto_closure_iSup V hmono (u n))

lemma modeSpan (T : H →L[ℝ] H) (u : ℕ → H) (a : ℝ) :
    Submodule.span ℝ (range (mode T u a)) = Submodule.span ℝ (range (residual T u a)) := by
  unfold mode
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]

lemma modes (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u) (a : ℝ) :
    (∀ n, Tendsto (approx T u a n) atTop (𝓝 (residual T u a n))) ∧
    (∀ n, mode T u a n ∈ eigenspace T.toLinearMap a) ∧
    ∀ M : Submodule ℝ H, IsClosed (M : Set H) → (∀ n, mode T u a n ∈ M) →
      eigenspace T.toLinearMap a ≤ M := by
  obtain ⟨P, hp, hfix, ht⟩ := projection hs hu a
  have hr (n : ℕ) : residual T u a n = P (u n) := (ht n).limUnder_eq
  refine ⟨fun n => by rw [hr]; exact ht n, ?_, ?_⟩
  · have hle : Submodule.span ℝ (range (mode T u a)) ≤ eigenspace T.toLinearMap a := by
      rw [modeSpan, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [hr]
      exact hp _
    exact fun n => hle (Submodule.subset_span (mem_range_self n))
  · intro M hm hmem v hv
    have hle : Submodule.span ℝ (range (residual T u a)) ≤ M := by
      rw [← modeSpan, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hmem n
    rw [← hfix v hv]
    refine hu.induction_on (p := fun w => P w ∈ M) v (hm.preimage P.continuous) ?_
    intro n
    rw [← hr]
    exact hle (Submodule.subset_span (mem_range_self n))

lemma orthonormalModes (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u) :
    Orthonormal ℝ (basisFun T u) := by
  refine ⟨fun i => gramSchmidtNormed_unit_length' i.prop, ?_⟩
  rintro ⟨⟨a,n⟩, hn⟩ ⟨⟨b,m⟩, hm⟩ hne
  by_cases hab : a = b
  · subst b
    have hnm : n ≠ m := fun e => hne (Subtype.ext (Prod.ext rfl e))
    change ⟪mode T u a n, mode T u a m⟫_ℝ = 0
    simp [mode, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℝ (residual T u a) hnm]
  · exact hs.orthogonalFamily_eigenspaces hab
      ⟨_, (modes hs hu a).2.1 n⟩ ⟨_, (modes hs hu b).2.1 m⟩

lemma total (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u) :
    (Submodule.span ℝ (range (basisFun T u))).topologicalClosure = ⊤ := by
  let M := Submodule.span ℝ (range (basisFun T u))
  have hle : (⨆ a, eigenspace T.toLinearMap a) ≤ M.topologicalClosure := by
    refine iSup_le fun a => (modes hs hu a).2.2 _ M.isClosed_topologicalClosure ?_
    intro n
    apply M.le_topologicalClosure
    by_cases h : mode T u a n = 0
    · rw [h]
      exact M.zero_mem
    · exact Submodule.subset_span ⟨⟨(a, n), h⟩, rfl⟩
  have ho := Submodule.orthogonal_le hle
  rw [Submodule.orthogonal_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at ho
  change M.topologicalClosure = ⊤
  rw [← M.orthogonal_orthogonal_eq_closure, bot_unique ho, Submodule.bot_orthogonal_eq_top]

lemma eigenCriterion (hT : ∀ f, ⇑(T f) =ᵐ[μ] transform f) (a : ℝ) (f : H) :
    f ∈ eigenspace T.toLinearMap a ↔ transform f =ᵐ[μ] fun x => a * f x := by
  rw [mem_eigenspace_iff]
  change T f = a • f ↔ _
  constructor
  · intro h
    have he := (hT f).symm
    rw [h] at he
    exact he.trans (Lp.coeFn_smul a f)
  · intro h
    exact Lp.ext (((hT f).trans h).trans (Lp.coeFn_smul a f).symm)

/- 单位特征向量 v 附近的试探向量 w 满足 ⟪v,w⟫ ≥ 1/2。
由自伴性可用残差控制 a - q，再用两次稠密性取到精确下确界。 -/
lemma candidate_eq (hs : T.toLinearMap.IsSymmetric) (hu : DenseRange u)
    {v : H} {a : ℝ} {k : ℕ} (hv : ‖v‖ = 1) (he : T v = a • v)
    (hk : dist v (u k) < 1 / 4) : candidate T u k = a := by
  let F (w : H) (q : ℝ) := max (-‖T‖) (q + 2 * ‖T w - q • w‖)
  let S := {r : ℝ | ∃ (j : ℕ) (q : ℚ), dist (u j) (u k) < 1 / 4 ∧ r = F (u j) q}
  have hn : S.Nonempty := ⟨F (u k) 0, k, 0, by simp, by simp⟩
  have hb : BddBelow S := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨j, q, _, rfl⟩
    exact le_max_left _ _
  change sInf S = a
  apply le_antisymm
  · have hle (w : H) (q : ℝ) : 1 / 4 ≤ dist w (u k) ∨ sInf S ≤ F w q := by
      have h₁ : IsClosed {z : H | 1 / 4 ≤ dist z (u k)} :=
        isClosed_le continuous_const (by fun_prop)
      have h₂ : IsClosed {z : H | sInf S ≤ F z q} :=
        isClosed_le continuous_const (by unfold F; fun_prop)
      refine hu.induction_on (p := fun z => 1 / 4 ≤ dist z (u k) ∨ sInf S ≤ F z q) w
        (h₁.union h₂) ?_
      intro j
      by_cases hj : 1 / 4 ≤ dist (u j) (u k)
      · exact Or.inl hj
      right
      refine Rat.denseRange_cast.induction_on (p := fun r : ℝ => sInf S ≤ F (u j) r) q
        (isClosed_le continuous_const (by unfold F; fun_prop)) ?_
      exact fun r => csInf_le hb ⟨j, r, lt_of_not_ge hj, rfl⟩
    have ha := T.le_opNorm v
    rw [he, norm_smul, hv, mul_one, mul_one, Real.norm_eq_abs] at ha
    have hl : -‖T‖ ≤ a := (abs_le.mp ha).1
    simpa [F, he, max_eq_right hl] using (hle v a).resolve_left (not_le.mpr hk)
  · apply le_csInf hn
    rintro _ ⟨j, q, hj, rfl⟩
    refine le_max_of_le_right ?_
    have hd : ‖v - u j‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle v (u k) (u j), dist_comm (u j) (u k)]
    have hi := real_inner_le_norm v (v - u j)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hv] at hi
    have hp : 1 / 2 ≤ ⟪v, u j⟫_ℝ := by linarith
    have hq := real_inner_le_norm v (T (u j) - (q : ℝ) • u j)
    have hsym : ⟪v, T (u j)⟫_ℝ = ⟪T v, u j⟫_ℝ := (hs v (u j)).symm
    rw [inner_sub_right, hsym, he, real_inner_smul_left, inner_smul_right, hv] at hq
    rcases le_total a (q : ℝ) with h | h
    · linarith [norm_nonneg (T (u j) - (q : ℝ) • u j)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)]

end GaussianBasis

open GaussianBasis TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_478650_c2.main := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let T : H →L[ℝ] H := ⟨op, compact.continuous⟩
  have hs : T.toLinearMap.IsSymmetric := symmetric
  have hT : ∀ f, ⇑(T f) =ᵐ[μ] transform f := op_ae
  refine ⟨⟨denseSeq H, denseRange_denseSeq H⟩,
    fun f x hx => (rowLp x hx).integrable_mul (Lp.memLp f),
    T, hT, fun u hu => ?_⟩
  refine ⟨fun a => (modes hs hu a).1, orthonormalModes hs hu, total compact hs hu, ?_, ?_⟩
  · intro i
    exact (eigenCriterion hT _ _).mp ((modes hs hu i.val.1).2.1 i.val.2)
  · intro a
    constructor
    · rintro ⟨f, hf, h⟩
      have he := (eigenCriterion hT a f).mpr h
      let v := ‖f‖⁻¹ • f
      have hv : ‖v‖ = 1 := by
        rw [show v = ‖f‖⁻¹ • f from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
      obtain ⟨k, hk⟩ := hu.exists_dist_lt v (by norm_num : (0 : ℝ) < 1 / 4)
      refine ⟨⟨k, candidate_eq hs hu hv (Module.End.mem_eigenspace_iff.mp
        ((Module.End.eigenspace T.toLinearMap a).smul_mem (‖f‖⁻¹) he)) hk⟩, ?_⟩
      by_contra! hz
      have hle := (modes hs hu a).2.2 ⊥ (by simp) (fun n => hz n)
      exact hf (hle ((eigenCriterion hT a f).mpr h))
    · rintro ⟨_, n, hn⟩
      exact ⟨_, hn, (eigenCriterion hT a _).mp ((modes hs hu a).2.1 n)⟩
