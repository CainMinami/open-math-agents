import OMAStatements.S_mo_73019_c2

open OMA.S_mo_73019_c2 Filter Topology MeasureTheory
noncomputable section
namespace MercerApprox

variable {b : Box} {K : ℕ}

/- 线性泛函在有界集上的弱星收敛，允许测试函数随网格变化。 -/
structure WeakLimit (l : Filter ℕ) (A : ℕ → Form b) (L : Form b) : Prop where
  bounded : ∃ B : ℝ, ∀ n, ‖A n‖ ≤ B
  test : ∀ v : Test b, Tendsto (fun n => A n v) l (𝓝 (L v))

variable {l : Filter ℕ} {A : ℕ → Form b} {L : Form b}

lemma weakCompact (u : Ultrafilter ℕ) (hb : ∃ B : ℝ, ∀ n, ‖A n‖ ≤ B) :
    ∃ M : Form b, WeakLimit (u : Filter ℕ) A M := by
  obtain ⟨B, hB⟩ := hb
  let a : ℕ → WeakDual ℝ (Test b) := fun n => StrongDual.toWeakDual (A n)
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Test b)) B
  obtain ⟨M, _, hM⟩ := hc.ultrafilter_le_nhds' (u.map a) (by
    apply Ultrafilter.mem_map.mpr
    apply Filter.Eventually.of_forall
    intro n
    change dist (A n) 0 ≤ B
    exact (dist_zero_right (A n)).le.trans (hB n))
  have ht : Tendsto a (u : Filter ℕ) (𝓝 M) := hM
  exact ⟨WeakDual.toStrongDual M, ⟨B, hB⟩, fun v =>
    ((WeakDual.eval_continuous v).tendsto M).comp ht⟩

lemma WeakLimit.vary {X : Type} {p : Filter X} {d : X → ℕ}
    (h : WeakLimit l A L) (hd : Tendsto d p l)
    {v : X → Test b} {w : Test b} (hv : Tendsto v p (𝓝 w)) :
    Tendsto (fun t => A (d t) (v t)) p (𝓝 (L w)) := by
  obtain ⟨B, hB⟩ := h.bounded
  have hzero : Tendsto (fun t => A (d t) (v t - w)) p (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t => B * ‖v t - w‖)
    · exact fun t => ((A (d t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul B
  simpa [map_sub, Function.comp_def] using hzero.add ((h.test w).comp hd)

lemma WeakLimit.apply {v : ℕ → Test b} {w : Test b}
    (h : WeakLimit l A L) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => A n (v n)) l (𝓝 (L w)) :=
  h.vary tendsto_id hv

def probe {X : Type} [TopologicalSpace X] (M : Form b) (r : C(X, Test b)) : C(X, ℝ) :=
  ⟨fun x => M (r x), M.continuous.comp r.continuous⟩

/-- 紧参数族上收敛一致。这一步同时适用于核函数及其各阶导数。 -/
lemma WeakLimit.uniform {X : Type} [TopologicalSpace X] [CompactSpace X]
    (h : WeakLimit l A L) (r : C(X, Test b)) :
    Tendsto (fun n => probe (A n) r) l (𝓝 (probe L r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have H : ∀ᶠ z : ℕ × X in l ×ˢ 𝓝ˢ (Set.univ : Set X),
      dist (A z.1 (r z.2)) (L (r z.2)) < ε := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro x _
    have hv : Tendsto (fun z : ℕ × X => r z.2) (l ×ˢ 𝓝 x) (𝓝 (r x)) :=
      (r.continuous.tendsto x).comp tendsto_snd
    have ht := (h.vary tendsto_fst hv).dist ((L.continuous.tendsto _).comp hv)
    exact ht.eventually (gt_mem_nhds (by simpa using he))
  exact H.curry.mono fun n hn => (ContinuousMap.dist_lt_iff he).mpr
    (fun x => hn.self_of_nhdsSet x (Set.mem_univ x))

def rows (k : Covariance b) : C(D b, Test b) :=
  ⟨fun x => k.row x, k.smooth.continuous.comp continuous_subtype_val⟩

lemma WeakLimit.action (h : WeakLimit l A L) (k : Covariance b) (v : Test b) :
    Tendsto (fun n => OMA.S_mo_73019_c2.action k (A n) v) l
      (𝓝 (OMA.S_mo_73019_c2.action k L v)) :=
  h.uniform (X := D b) ⟨fun x => v * k.row x,
    continuous_const.mul (k.smooth.continuous.comp continuous_subtype_val)⟩

abbrev Directions (m : Fin 4) := Fin m.val → Metric.closedBall (0 : Plane) 1

lemma order_le (m : Fin 4) : (m.val : WithTop ℕ∞) ≤ 3 := by
  have hm : m.val ≤ 3 := by omega
  exact_mod_cast hm

def jet (k : Covariance b) (m : Fin 4) : C(D b × Directions m, Test b) where
  toFun z := iteratedFDeriv ℝ m.val k.row z.1 (fun j => (z.2 j).val)
  continuous_toFun := by
    have hc := k.smooth.continuous_iteratedFDeriv (order_le m)
    exact (hc.comp (continuous_subtype_val.comp continuous_fst)).eval
      (continuous_pi fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

def Accurate (K : ℕ) (b : Box) (ε : ℝ) (F G : Plane → ℝ) : Prop :=
  ∀ (m : Fin 4) (x : D b) (v : Fin m.val → Metric.closedBall (0 : Plane) 1),
    |iteratedFDeriv ℝ m.val F x (fun j => (v j).val) -
     iteratedFDeriv ℝ m.val G x (fun j => (v j).val)| < ε / (15 * ((K : ℝ) + 1))

lemma sum_budget {ε : ℝ} {F G : Fin K → Plane → ℝ} (he : 0 < ε)
    (ha : ∀ i, Accurate K b ε (F i) (G i)) : TotalErrorBelow b ε F G := by
  let c := ε / (15 * ((K : ℝ) + 1))
  refine ⟨fun _ _ => c, fun i m x v => (ha i m x v).le, ?_⟩
  have h4 : (∑ m : Fin 4, (2 : ℝ)^m.val * c) = 15 * c := by
    norm_num [Fin.sum_univ_succ]
    ring
  simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold c
  rw [← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

lemma WeakLimit.accurate (h : WeakLimit l A L) (k : Covariance b)
    {a : ℕ → ℝ} {t ε : ℝ} (ha : Tendsto a l (𝓝 t)) (ht : 0 < t) (he : 0 < ε) (K : ℕ) :
    ∀ᶠ n in l, Accurate K b ε (⇑((a n)⁻¹ • A n) ∘ k.row) (⇑(t⁻¹ • L) ∘ k.row) := by
  unfold Accurate
  apply eventually_all.mpr
  intro m
  have hj := (ha.inv₀ ht.ne').smul (h.uniform (jet k m))
  have hε : 0 < ε / (15 * ((K : ℝ) + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hj _ hε] with n hn
  intro x v
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ k.smooth.contDiffAt (order_le m),
    ContinuousLinearMap.iteratedFDeriv_comp_left _ k.smooth.contDiffAt (order_le m)]
  have hx := (ContinuousMap.dist_lt_iff hε).mp hn (x,v)
  rw [Real.dist_eq] at hx
  exact hx

section Matrix
variable {k : Covariance b} {g : Grid b}

def sample (g : Grid b) (v : Test b) : Fin g.n → ℝ := fun a => v (g.node a)

lemma lin_eq (g : Grid b) (z : Fin g.n → ℝ) (v : Test b) :
    g.lin z v = g.pair z (sample g v) := by
  simp only [Grid.lin, sum_apply, smul_apply,
    smul_eq_mul, ContinuousMap.evalCLM_apply, Grid.pair, sample]

lemma quad_mul (g : Grid b) (v w : Test b) :
    g.quad (v * w) = g.pair (sample g v) (sample g w) := by
  simp only [Grid.quad, lin_eq, Grid.pair, sample, Pi.one_apply,
    ContinuousMap.mul_apply, mul_one, mul_assoc]

lemma area_eq (v : Test b) :
    areaIntegral b v = ∫ x, v x ∂(area b : Measure (D b)) := by
  unfold areaIntegral
  rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) _ v)

lemma quad_eq (g : Grid b) (v : Test b) :
    g.quad v = ∫ x, v (g.node (g.cell x)) ∂(area b : Measure (D b)) := by
  have hi : Integrable (sample g v) ((area b : Measure (D b)).map g.cell) :=
    Integrable.of_finite
  refine Eq.trans ?_ (integral_map g.measurable.aemeasurable hi.aestronglyMeasurable)
  rw [integral_fintype hi]
  simp only [Grid.quad, lin_eq, Grid.pair, Pi.one_apply, mul_one, g.weight, smul_eq_mul]

lemma mass (g : Grid b) : ∑ a, g.w a = areaIntegral b 1 := by
  have h := quad_eq g 1
  rw [area_eq]
  simpa [Grid.quad, lin_eq, Grid.pair, sample] using h

lemma quadrature {g : ℕ → Grid b}
    (hg : ∀ x : D b, Tendsto (fun n => (g n).node ((g n).cell x)) atTop (𝓝 x))
    (v : Test b) : Tendsto (fun n => (g n).quad v) atTop (𝓝 (areaIntegral b v)) := by
  simp only [quad_eq, area_eq]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖v‖)
  · intro n
    exact ((measurable_of_finite (sample (g n) v)).comp (g n).measurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun _ => v.norm_coe_le_norm _
  · exact Eventually.of_forall fun x => (v.continuous.tendsto x).comp (hg x)

lemma lin_bound (g : Grid b) (z : Fin g.n → ℝ) :
    ‖g.lin z‖ ≤ areaIntegral b 1 + g.pair z z := by
  have h : (∑ a, ‖g.w a * z a‖) ≤ areaIntegral b 1 + g.pair z z := by
    rw [← (mass g), Grid.pair, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    have hw := (g.pos a).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, mul_assoc]
    have hz : |z a| ≤ 1 + z a * z a := by
      nlinarith [sq_nonneg (|z a| - 1), sq_abs (z a)]
    nlinarith [mul_le_mul_of_nonneg_left hz hw]
  apply (g.lin z).opNorm_le_bound ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans h)
  intro v
  rw [lin_eq, Grid.pair]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg v)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm _) (norm_nonneg _)

lemma quad_bound (g : Grid b) : ‖g.quad‖ ≤ areaIntegral b 1 + areaIntegral b 1 := by
  have h : g.pair 1 1 = areaIntegral b 1 := by
    simpa [Grid.pair] using (mass g)
  exact h ▸ lin_bound g 1

def coeff (s : Solve k K g) (i : Fin K) : Form b := g.lin (s.u i)

lemma coeff_bound (s : Solve k K g) (i : Fin K) :
    ‖coeff s i‖ ≤ areaIntegral b 1 + 1 := by
  simpa only [coeff, s.orth, if_true] using lin_bound g (s.u i)

lemma node_eq (s : Solve k K g) (i : Fin K) (a : Fin g.n) :
    sample g (probe (coeff s i) (rows k)) a = s.θ i * s.u i a := by
  change g.lin (s.u i) (k.row (g.node a)) = _
  rw [lin_eq]
  exact s.eigen i a

lemma disc_cross (s : Solve k K g) (i j : Fin K) :
    coeff s i (probe (coeff s j) (rows k)) = s.θ j * (if i = j then 1 else 0) := by
  rw [← s.orth i j, coeff, lin_eq, Grid.pair, Grid.pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [node_eq]
  ring

lemma disc_repr (s : Solve k K g) (i : Fin K) (v : Test b) :
    g.quad (probe (coeff s i) (rows k) * v) = s.θ i * coeff s i v := by
  rw [quad_mul, coeff, lin_eq, Grid.pair, Grid.pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change g.w a * sample g (probe (coeff s i) (rows k)) a * sample g v a = _
  rw [node_eq]
  ring

lemma disc_top (s : Solve k K g) (i : Fin K) (v : Test b) :
    g.quad (v * action k g.quad v) ≤ s.θ i * g.quad (v * v) +
      ∑ j ∈ Finset.Iio i, s.θ j * (coeff s j v)^2 := by
  have hz : sample g (action k g.quad v) = g.mat k (sample g v) := by
    funext a
    exact quad_mul g v (k.row (g.node a))
  simp only [quad_mul, hz, coeff, lin_eq]
  exact s.top i (sample g v)

end Matrix

/- 先保留未除以特征值的延拓。它在正性尚未证明时也有良好的极限。 -/
structure LimitSystem (k : Covariance b) (t : Fin K → ℝ) (M : Fin K → Form b) : Prop where
  nonneg : ∀ i, 0 ≤ t i
  cross : ∀ i j, M i (probe (M j) (rows k)) = t j * (if i = j then 1 else 0)
  repr : ∀ i v, areaIntegral b (probe (M i) (rows k) * v) = t i * M i v
  top : ∀ i (v : Test b), areaIntegral b (v * action k (areaIntegral b) v) ≤
    t i * areaIntegral b (v * v) + ∑ j ∈ Finset.Iio i, t j * (M j v)^2

variable {k : Covariance b} {t : Fin K → ℝ} {M : Fin K → Form b}

lemma spectralLimit [l.NeBot] {g : ℕ → Grid b} (s : ∀ n, Solve k K (g n))
    (hq : WeakLimit l (fun n => (g n).quad) (areaIntegral b))
    (hm : ∀ i, WeakLimit l (fun n => coeff (s n) i) (M i)) :
    ∃ r : Fin K → ℝ, (∀ i, Tendsto (fun n => (s n).θ i) l (𝓝 (r i))) ∧
      LimitSystem k r M := by
  let r : Fin K → ℝ := fun i => M i (probe (M i) (rows k))
  have hr (i : Fin K) : Tendsto (fun n => (s n).θ i) l (𝓝 (r i)) := by
    apply ((hm i).apply ((hm i).uniform (rows k))).congr'
    exact Eventually.of_forall fun n => by simp only [disc_cross, if_true, mul_one]
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · exact fun i => ge_of_tendsto (hr i) (Eventually.of_forall fun n => (s n).nonneg i)
  · intro i j
    exact tendsto_nhds_unique_of_eventuallyEq ((hm i).apply ((hm j).uniform (rows k)))
      ((hr j).mul tendsto_const_nhds) (Eventually.of_forall fun n => disc_cross (s n) i j)
  · intro i v
    exact tendsto_nhds_unique_of_eventuallyEq
      (hq.apply (((hm i).uniform (rows k)).mul (tendsto_const_nhds (x := v))))
      ((hr i).mul ((hm i).test v)) (Eventually.of_forall fun n => disc_repr (s n) i v)
  · intro i v
    have hs : Tendsto
        (fun n => ∑ j ∈ Finset.Iio i, (s n).θ j * (coeff (s n) j v)^2)
        l (𝓝 (∑ j ∈ Finset.Iio i, r j * (M j v)^2)) :=
      tendsto_finsetSum _ fun j _ => (hr j).mul (((hm j).test v).pow 2)
    exact le_of_tendsto_of_tendsto'
      (hq.apply ((tendsto_const_nhds (x := v)).mul (hq.action k v)))
      (((hr i).mul (hq.test (v * v))).add hs) (fun n => disc_top (s n) i v)

lemma LimitSystem.positive (h : LimitSystem k t M) (hk : HasModes k K) (i : Fin K) :
    0 < t i := by
  obtain ⟨v, horth, hpos⟩ := hk i (fun j => probe (M j) (rows k))
  have hzero : (∑ j ∈ Finset.Iio i, t j * (M j v)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [sq, ← mul_assoc, ← h.repr, horth j (Finset.mem_Iio.mp hj), zero_mul]
  refine lt_of_le_of_ne (h.nonneg i) fun he => ?_
  have hup := h.top i v
  rw [← he, zero_mul, hzero, add_zero] at hup
  exact hpos.not_ge hup

def mode (k : Covariance b) (r : ℝ) (N : Form b) : Test b :=
  r⁻¹ • probe N (rows k)

lemma LimitSystem.density (h : LimitSystem k t M) (ht : ∀ i, 0 < t i)
    (i : Fin K) (v : Test b) : areaIntegral b (mode k (t i) (M i) * v) = M i v := by
  rw [mode, smul_mul_assoc, map_smul, smul_eq_mul, h.repr, inv_mul_cancel_left₀ (ht i).ne']

lemma LimitSystem.leading (h : LimitSystem k t M) (ht : ∀ i, 0 < t i) :
    Leading k t (fun i => mode k (t i) (M i)) := by
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro i j
    change areaIntegral b (mode k (t i) (M i) * mode k (t j) (M j)) = _
    rw [h.density ht, mode, map_smul, smul_eq_mul, h.cross, inv_mul_cancel_left₀ (ht j).ne']
  · intro i
    ext x
    change areaIntegral b (mode k (t i) (M i) * k.row x) =
      (t i • mode k (t i) (M i)) x
    rw [h.density ht, mode, smul_inv_smul₀ (ht i).ne']
    rfl
  · intro i v hv
    have hz : (∑ j ∈ Finset.Iio i, t j * (M j v)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [← h.density ht j v, hv j (Finset.mem_Iio.mp hj), zero_pow (by decide : 2 ≠ 0), mul_zero]
    simpa only [hz, add_zero] using h.top i v

section Diagonalize
open scoped InnerProductSpace

/- 有序实对称谱分解中的前 K 个向量满足去掉先前模式后的 Rayleigh 上界。 -/
lemma scalar_bound {n : ℕ} (h : K ≤ n) (r z : Fin n → ℝ)
    (hr : Antitone r) (i : Fin K) (hi : 0 ≤ r (Fin.castLE h i)) :
    (∑ j, r j * (z j)^2) ≤ r (Fin.castLE h i) * (∑ j, (z j)^2) +
      ∑ j ∈ Finset.Iio i, r (Fin.castLE h j) * (z (Fin.castLE h j))^2 := by
  have hsum : (∑ j ∈ Finset.Iio i, r (Fin.castLE h j) * (z (Fin.castLE h j))^2) =
      ∑ j : Fin n with j < Fin.castLE h i, r j * (z j)^2 := by
    refine Finset.sum_bij (fun j _ => Fin.castLE h j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show j < i from Finset.mem_Iio.mp hj)⟩
    · exact fun _ _ _ _ he => Fin.castLE_injective h he
    · intro j hj
      have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hji.trans i.isLt⟩, Finset.mem_Iio.mpr hji, rfl⟩
  rw [hsum, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · exact le_add_of_nonneg_left (mul_nonneg hi (sq_nonneg _))
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_right (hr (le_of_not_gt hj)) (sq_nonneg _)

lemma spectral_bound {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : K ≤ n) (T : E →ₗ[ℝ] E) (e : OrthonormalBasis (Fin n) ℝ E)
    (r : Fin n → ℝ) (hr : Antitone r) (hs : T.IsSymmetric)
    (he : ∀ j, T (e j) = r j • e j) (x : E) (i : Fin K) (hi : 0 ≤ r (Fin.castLE h i)) :
    ⟪x, T x⟫_ℝ ≤ r (Fin.castLE h i) * ⟪x, x⟫_ℝ +
      ∑ j ∈ Finset.Iio i, r (Fin.castLE h j) * ⟪e (Fin.castLE h j), x⟫_ℝ ^ 2 := by
  have hq : ⟪x, T x⟫_ℝ = ∑ j, r j * ⟪e j, x⟫_ℝ ^ 2 := by
    rw [← e.sum_inner_mul_inner x (T x)]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (e j) x, ← hs (e j) x, he, real_inner_smul_left]
    ring
  have hnorm : ⟪x, x⟫_ℝ = ∑ j, ⟪e j, x⟫_ℝ ^ 2 := by
    rw [← e.sum_inner_mul_inner x x]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (e j) x, sq]
  rw [hq, hnorm]
  exact scalar_bound h r (fun j => ⟪e j, x⟫_ℝ) hr i hi

abbrev Vec (g : Grid b) := EuclideanSpace ℝ (Fin g.n)

def scale (g : Grid b) (z : Fin g.n → ℝ) : Vec g :=
  WithLp.toLp 2 (fun a => Real.sqrt (g.w a) * z a)

def unscale (g : Grid b) (x : Vec g) (a : Fin g.n) : ℝ :=
  x a / Real.sqrt (g.w a)

lemma scale_back (g : Grid b) (x : Vec g) : scale g (unscale g x) = x := by
  apply PiLp.ext
  intro a
  change Real.sqrt (g.w a) * (x a / Real.sqrt (g.w a)) = x a
  exact mul_div_cancel₀ _ (Real.sqrt_pos_of_pos (g.pos a)).ne'

lemma pair_inner (g : Grid b) (v z : Fin g.n → ℝ) :
    g.pair v z = ⟪scale g v, scale g z⟫_ℝ := by
  rw [PiLp.inner_apply, Grid.pair]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.inner_apply]
  change g.w a * v a * z a = (Real.sqrt (g.w a) * v a) * (Real.sqrt (g.w a) * z a)
  conv_lhs => rw [← Real.mul_self_sqrt (g.pos a).le]
  ring

def symmMatrix (g : Grid b) (k : Covariance b) : Matrix (Fin g.n) (Fin g.n) ℝ :=
  fun a d => Real.sqrt (g.w a) * Real.sqrt (g.w d) * k.row (g.node a) (g.node d)

lemma symmMatrix_hermitian (g : Grid b) (k : Covariance b) :
    (symmMatrix g k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hrad : radius (g.node j) (g.node i) = radius (g.node i) (g.node j) := by
    unfold radius
    congr 1
    ring
  simp only [star_trivial, symmMatrix, k.radial, hrad]
  ring

lemma scale_mat (g : Grid b) (k : Covariance b) (z : Fin g.n → ℝ) :
    scale g (g.mat k z) = (symmMatrix g k).toEuclideanLin (scale g z) := by
  apply PiLp.ext
  intro a
  change Real.sqrt (g.w a) * (∑ d, g.w d * z d * k.row (g.node a) (g.node d)) =
    ∑ d, symmMatrix g k a d * (Real.sqrt (g.w d) * z d)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold symmMatrix
  conv_lhs => rw [← Real.mul_self_sqrt (g.pos d).le]
  ring

lemma mat_nonneg (g : Grid b) (k : Covariance b) (z : Fin g.n → ℝ) :
    0 ≤ g.pair z (g.mat k z) := by
  apply (k.psd g.n g.node (fun a => g.w a * z a)).trans
  unfold Grid.mat Grid.pair
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma solve_of_basis (k : Covariance b) (g : Grid b) (hn : K ≤ g.n)
    (e : OrthonormalBasis (Fin g.n) ℝ (Vec g)) (r : Fin g.n → ℝ)
    (hr : Antitone r)
    (he : ∀ j, (symmMatrix g k).toEuclideanLin (e j) = r j • e j) :
    Nonempty (Solve k K g) := by
  let u : Fin K → Fin g.n → ℝ := fun i => unscale g (e (Fin.castLE hn i))
  let θ : Fin K → ℝ := fun i => r (Fin.castLE hn i)
  have hu (i : Fin K) : scale g (u i) = e (Fin.castLE hn i) := scale_back _ _
  have ho (i j : Fin K) : g.pair (u i) (u j) = if i = j then 1 else 0 := by
    simp only [pair_inner, hu, orthonormal_iff_ite.mp e.orthonormal,
      (Fin.castLE_injective hn).eq_iff]
  have hθ (i : Fin K) : 0 ≤ θ i := by
    have h := mat_nonneg g k (u i)
    rw [pair_inner, scale_mat, hu, he, real_inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, if_pos rfl, mul_one] at h
    exact h
  refine ⟨⟨θ, u, hθ, ho, ?_, ?_⟩⟩
  · intro i a
    have hi : scale g (g.mat k (u i)) = θ i • scale g (u i) := by
      rw [scale_mat, hu, he]
    have ha := congrArg (fun x : Vec g => x a) hi
    change Real.sqrt (g.w a) * g.mat k (u i) a =
      θ i * (Real.sqrt (g.w a) * u i a) at ha
    apply mul_left_cancel₀ (Real.sqrt_pos_of_pos (g.pos a)).ne'
    rw [ha, mul_left_comm]
  · intro i z
    simp only [pair_inner, scale_mat, hu]
    exact spectral_bound hn _ e r hr
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmMatrix_hermitian g k)) he (scale g z) i (hθ i)

lemma solve_exists (k : Covariance b) (g : Grid b) (hn : K ≤ g.n) :
    Nonempty (Solve k K g) := by
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmMatrix_hermitian g k)
  have hd : Module.finrank ℝ (Vec g) = g.n :=
    finrank_euclideanSpace.trans (Fintype.card_fin g.n)
  exact solve_of_basis k g hn (hs.eigenvectorBasis hd) (hs.eigenvalues hd)
    (hs.eigenvalues_antitone hd) (fun j => hs.apply_eigenvectorBasis hd j)

end Diagonalize

def CloseModes (k : Covariance b) (ε : ℝ) {g : Grid b} (s : Solve k K g) : Prop :=
  (∀ i, 0 < s.θ i) ∧
  ∃ (lam : Fin K → ℝ) (f : Fin K → Test b) (F : Fin K → Plane → ℝ),
    Leading k lam f ∧ (∀ i, ContDiff ℝ 3 (F i)) ∧
    (∀ i (x : D b), F i x = f i x) ∧
    (∀ i, |s.θ i - lam i| < ε) ∧
    (∀ i, ContDiff ℝ 3 (reconstruct k g s i)) ∧
    TotalErrorBelow b ε (reconstruct k g s) F

lemma convergence (hk : HasModes k K) {g : ℕ → Grid b}
    (hg : ∀ x : D b, Tendsto (fun n => (g n).node ((g n).cell x)) atTop (𝓝 x))
    (s : ∀ n, Solve k K (g n)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, CloseModes k ε (s n) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro u hu
  have hq : WeakLimit (u : Filter ℕ) (fun n => (g n).quad) (areaIntegral b) :=
    ⟨⟨_, fun n => quad_bound (g n)⟩, fun v => (quadrature hg v).mono_left hu⟩
  have h (i : Fin K) : ∃ N : Form b, WeakLimit (u : Filter ℕ) (fun n => coeff (s n) i) N :=
    weakCompact u ⟨_, fun n => coeff_bound (s n) i⟩
  choose M hm using h
  obtain ⟨t, hθ, hs⟩ := spectralLimit s hq hm
  have ht := hs.positive hk
  let F (i : Fin K) := ⇑((t i)⁻¹ • M i) ∘ k.row
  have hc (i : Fin K) : ContDiff ℝ 3 (F i) :=
    ((t i)⁻¹ • M i).contDiff.comp k.smooth
  have hval : ∀ᶠ n in (u : Filter ℕ), ∀ i, |(s n).θ i - t i| < ε :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hθ i) ε he
  have herr : ∀ᶠ n in (u : Filter ℕ), ∀ i,
      Accurate K b ε (reconstruct k (g n) (s n) i) (F i) :=
    eventually_all.mpr fun i => (hm i).accurate k (hθ i) (ht i) he K
  have hpos : ∀ᶠ n in (u : Filter ℕ), ∀ i, 0 < (s n).θ i :=
    eventually_all.mpr fun i => (hθ i).eventually (lt_mem_nhds (ht i))
  have hrec (n : ℕ) (i : Fin K) : ContDiff ℝ 3 (reconstruct k (g n) (s n) i) :=
    (((s n).θ i)⁻¹ • coeff (s n) i).contDiff.comp k.smooth
  exact (hpos.and (hval.and herr)).mono fun n hgood =>
    ⟨hgood.1, t, fun i => mode k (t i) (M i), F, hs.leading ht, hc, fun _ _ => rfl,
      hgood.2.1, hrec n, sum_budget he hgood.2.2⟩

lemma uniform_mesh (hk : HasModes k K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : Grid b), g.Fine δ → ∀ s : Solve k K g, CloseModes k ε s := by
  by_contra h
  have bad (δ : ℝ) (hδ : 0 < δ) :
      ∃ g : Grid b, g.Fine δ ∧ ∃ s : Solve k K g, ¬ CloseModes k ε s := by
    by_contra! good
    exact h ⟨δ, hδ, good⟩
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg s hs using fun n => bad (d n) (hd n)
  have href (x : D b) : Tendsto (fun n => (g n).node ((g n).cell x)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hg n x).le) hd0)
  obtain ⟨n, hn⟩ := (convergence hk href s he).exists
  exact hs n hn

section Grids
open Set

/-- 即使位于矩形边界，每个相对开邻域也有正面积。 -/
lemma area_pos {U : Set (D b)} (ho : IsOpen U) (hne : U.Nonempty) :
    0 < (area b : Measure (D b)) U := by
  obtain ⟨V, hv, rfl⟩ := (isOpen_induced_iff (f := (Subtype.val : D b → Plane))).mp ho
  obtain ⟨x, hx⟩ := hne
  let R := Ioo b.lo.1 b.hi.1 ×ˢ Ioo b.lo.2 b.hi.2
  have hcl : closure R = Icc b.lo b.hi := by
    rw [Set.Icc_prod_eq]
    exact (closure_prod_eq.trans (by rw [closure_Ioo b.width.ne, closure_Ioo b.height.ne]))
  have hx' : x.val ∈ closure R := hcl.symm ▸ x.property
  have hpos : 0 < (volume : Measure Plane) (V ∩ R) :=
    (hv.inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos _ (mem_closure_iff.mp hx' V hv hx)
  change 0 < ((volume : Measure Plane).restrict (Icc b.lo b.hi)).comap
    (Subtype.val : D b → Plane) (Subtype.val ⁻¹' V)
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Measure.restrict_apply' measurableSet_Icc, image_preimage_eq_inter_range,
    Subtype.range_coe, inter_assoc, inter_self]
  exact hpos.trans_le (measure_mono (inter_subset_inter_right _ (hcl ▸ subset_closure)))

/-- 在有限点集上选可测的最近点编号，等距处按枚举次序处理。 -/
lemma nearest {n : ℕ} [Nonempty (Fin n)] (p : Fin n → D b) :
    ∃ a : D b → Fin n, Measurable a ∧ ∀ x j, dist (p (a x)) x ≤ dist (p j) x := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat (Fin n)
  let P (x : D b) (m : ℕ) := ∀ j, dist (p (q m)) x ≤ dist (p j) x
  have hp (x : D b) : ∃ m, P x m := by
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => dist (p j) x)
      Finset.univ_nonempty
    obtain ⟨m, rfl⟩ := hq i
    exact ⟨m, fun j => hi j (Finset.mem_univ _)⟩
  have hm (m : ℕ) : MeasurableSet {x | P x m} := by
    unfold P
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (isClosed_le
      (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)).measurableSet
  exact ⟨fun x => q (Nat.find (hp x)), (measurable_of_countable q).comp
    (measurable_find hp hm), fun x => Nat.find_spec (hp x)⟩

lemma cell_pos {n : ℕ} (p : Fin n → D b) (hinj : Function.Injective p)
    (a : D b → Fin n) (ha : Measurable a)
    (hmin : ∀ x j, dist (p (a x)) x ≤ dist (p j) x) (i : Fin n) :
    0 < ((area b : Measure (D b)).map a).real {i} := by
  let U := {x : D b | ∀ j, j ≠ i → dist (p i) x < dist (p j) x}
  have ho : IsOpen U := by
    unfold U
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
  have hi : p i ∈ U := by
    intro j hji
    rw [dist_self]
    exact dist_pos.mpr (hinj.ne hji)
  have hsub : U ⊆ a ⁻¹' {i} := by
    intro x hx
    change a x = i
    by_contra hxi
    exact (hx (a x) hxi).not_ge (hmin x i)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Measure.map_apply ha (measurableSet_singleton i)]
  exact ((area_pos ho ⟨p i, hi⟩).trans_le (measure_mono hsub)).ne'

lemma fine_grid (b : Box) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Grid b, K ≤ g.n ∧ g.Fine δ := by
  classical
  have : Infinite (D b) := Set.Icc.infinite
    (show b.lo < b.hi from ⟨⟨b.width.le, b.height.le⟩, fun h => b.width.not_ge h.1⟩)
  obtain ⟨u, _, hu, hcover⟩ :=
    (isCompact_univ (X := D b)).finite_cover_balls hδ
  obtain ⟨t, hsub, ht⟩ := Infinite.exists_superset_card_eq hu.toFinset
    (hu.toFinset.card + K + 1) (by omega)
  have : Nonempty (Fin t.card) := ⟨⟨0, by omega⟩⟩
  let p : Fin t.card → D b := fun i => (t.equivFin.symm i).val
  have hinj : Function.Injective p := Subtype.val_injective.comp t.equivFin.symm.injective
  obtain ⟨a, ha, hmin⟩ := nearest p
  let g : Grid b := ⟨t.card, p, a, ha, _, fun _ => rfl, cell_pos p hinj a ha hmin⟩
  refine ⟨g, show K ≤ t.card by omega, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
  let j := t.equivFin ⟨y, hsub (hu.mem_toFinset.mpr hy)⟩
  have hp : p j = y := by simp [p, j]
  apply (hmin x j).trans_lt
  rw [hp, dist_comm]
  exact hxy

end Grids

end MercerApprox

open MercerApprox

theorem OMA.solution : type_of% @OMA.S_mo_73019_c2.main := by
  intro b k K hk ε he
  obtain ⟨δ, hδ, h⟩ := uniform_mesh hk he
  exact ⟨δ, hδ, fine_grid b K hδ,
    fun g hn hg => ⟨solve_exists k g hn, h g hg⟩⟩
