import OMAStatements.S_mo_69395_c2

open Bundle Set Filter MeasureTheory Metric Manifold OMA.S_mo_69395_c2
open scoped Topology ENNReal NNReal ContDiff Pointwise

namespace BoundaryEntropy

variable {X M G : Type} [MetricSpace X] [MetricSpace M]

/-- 沿近似最短路径切分内蕴球，无需假设存在经过边界的光滑最短测地线。 -/
def CanCut (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ a b : ℝ, 0 < a → 0 < b → dist x y < a + b →
    ∃ z, dist x z ≤ a ∧ dist z y < b

section Riemannian

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X]
  [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]

include I in
lemma cut_riemannian : CanCut X := by
  intro x y a b ha hb hxy
  by_cases h : dist x y ≤ a
  · exact ⟨y, h, by simpa using hb⟩
  have hlen : riemannianEDist I x y < ENNReal.ofReal (a + b) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos ha hb)).2 hxy
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hlen
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hc
    (show a ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by
      rw [h0, h1, dist_self]
      exact ⟨ha.le, (not_le.mp h).le⟩)
  change dist x (γ t) = a at he
  refine ⟨γ t, he.le, ?_⟩
  have hd : edist x (γ t) + edist (γ t) y < ENNReal.ofReal (a + b) := by
    rw [IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I) (γ t)]
    rw [← pathELength_add ht.1 ht.2] at hl
    exact lt_of_le_of_lt (add_le_add
      (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1)
      (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2)) hl
  rw [edist_dist, he, edist_dist, ENNReal.ofReal_add ha.le hb.le,
    ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top, ENNReal.ofReal_lt_ofReal_iff hb] at hd
  exact hd

end Riemannian

section Counting

variable [Group G] [MulAction G X] [IsIsometricSMul G X]
  {p : X → M} (hp : IsQuotientCoveringMap p G)

/- 由底空间的紧致性，某个固定半径的球在覆盖变换下的像覆盖全空间。 -/
include hp in
lemma orbit_net [CompactSpace M] (o : X) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : X, ∃ g : G, dist z (g • o) < D := by
  let U : ℝ → Set M := fun r => p '' ball o r
  have hc : univ ⊆ ⋃ r, U r := by
    intro m _
    obtain ⟨z, rfl⟩ := hp.surjective m
    exact mem_iUnion.mpr ⟨dist z o + 1, z, mem_ball.mpr (by linarith), rfl⟩
  have hm : Monotone U := fun _ _ hrs => image_mono (ball_subset_ball hrs)
  obtain ⟨D, hD⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => (IsQuotientCoveringMap.isCoveringMap p G hp).isOpenMap _ isOpen_ball) hc hm.directed_le
  have hall : ∀ z : X, ∃ g : G, dist z (g • o) < D := by
    intro z
    obtain ⟨w, hw, he⟩ := hD (mem_univ (p z))
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he.symm
    exact ⟨g, by rw [dist_smul]; exact mem_ball.mp hw⟩
  obtain ⟨g, hg⟩ := hall o
  exact ⟨D, dist_nonneg.trans_lt hg, hall⟩

def deckBall (G : Type) [Group G] [MulAction G X] (o : X) (r : ℝ) : Set G :=
  {g | dist (g • o) o < r}

include hp in
omit [IsIsometricSMul G X] in
lemma deck_finite [ProperSpace X] (o : X) (r : ℝ) :
    (deckBall G o r).Finite := by
  have := hp.isCancelSMul
  have hd : IsDiscrete (p ⁻¹' {p o}) :=
    isDiscrete_iff_discreteTopology.mpr ((IsQuotientCoveringMap.isCoveringMap p G hp) (p o)).discreteTopology_fiber
  have hc := (isCompact_closedBall o r).inter_right
    ((isClosed_singleton (x := p o)).preimage hp.continuous)
  have hf := hc.finite (hd.mono inter_subset_right)
  apply Set.Finite.of_finite_image (f := fun g : G => g • o)
  · exact hf.subset (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨mem_closedBall.mpr (le_of_lt hg), hp.map_smul g⟩)
  · exact fun g _ k _ e => IsCancelSMul.right_cancel g k o e

/-- 在距起点 m + D 处切分，取距离切分点小于 D 的轨道点。
因而半径 m + n + 2D 对应的变换可写成半径 m + 2D 与 n + 2D 对应的两个变换之积。 -/
lemma deck_product (cut : CanCut X) {o : X} {D : ℝ} (hD : 0 < D)
    (net : ∀ z : X, ∃ g : G, dist z (g • o) < D) (m n : ℕ) :
    deckBall G o ((↑(m + n : ℕ) : ℝ) + 2 * D) ⊆
      (fun z : G × G => z.1 * z.2) ''
        (deckBall G o (m + 2 * D) ×ˢ deckBall G o (n + 2 * D)) := by
  intro k hk
  change dist (k • o) o < (↑(m + n : ℕ) : ℝ) + 2 * D at hk
  rw [Nat.cast_add, dist_comm] at hk
  obtain ⟨z, hz, hzk⟩ := cut o (k • o) (m + D) (n + D)
    (by positivity) (by positivity) (by linarith)
  obtain ⟨g, hg⟩ := net z
  refine ⟨(g, g⁻¹ * k), ⟨?_, ?_⟩, mul_inv_cancel_left g k⟩
  · change dist (g • o) o < (m : ℝ) + 2 * D
    rw [dist_comm]
    linarith [dist_triangle o z (g • o)]
  · change dist ((g⁻¹ * k) • o) o < (n : ℝ) + 2 * D
    rw [← dist_smul g, ← mul_smul, mul_inv_cancel_left, dist_comm (k • o)]
    linarith [dist_triangle (g • o) z (k • o), dist_comm z (g • o)]

end Counting

section Rates

/-- 从整数半径转到平移后的实半径。对数中的加法常数来自比较球的体积。 -/
lemma shifted_rate (u : ℕ → ℝ) {h : ℝ}
    (hu : Tendsto (fun n : ℕ => u n / n) atTop (𝓝 h)) (c k : ℝ) :
    Tendsto (fun r : ℝ => (u ⌊r + c⌋₊ + k) / r) atTop (𝓝 h) := by
  have ht : Tendsto (fun r : ℝ => r + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c tendsto_id
  have hf := tendsto_nat_floor_atTop.comp ht
  have hq : Tendsto (fun r : ℝ => (r + c) / r) atTop (𝓝 1) := by
    have hz : Tendsto (fun r : ℝ => c / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hw := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    rw [add_zero] at hw
    exact hw.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => by
      simp only [add_div, div_self hr.ne'])
  have hz : Tendsto (fun r : ℝ => k / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := (((hu.comp hf).mul (tendsto_nat_floor_div_atTop.comp ht)).mul hq).add hz
  rw [mul_one, mul_one, add_zero] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop 0)] with r hr hs
  change 0 < ⌊r + c⌋₊ at hr
  have hn : (⌊r + c⌋₊ : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hn, div_mul_div_cancel₀ hs.ne', add_div]

variable [Group G] [MulAction G X] [IsIsometricSMul G X]

noncomputable def countAt (G : Type) [Group G] [MulAction G X] (o : X) (D : ℝ)
    (n : ℕ) : ℝ := (deckBall G o (n + 2 * D)).ncard

lemma deck_rate {o : X} {D : ℝ} (hD : 0 < D) (cut : CanCut X)
    (net : ∀ z : X, ∃ g : G, dist z (g • o) < D)
    (fin : ∀ r, (deckBall G o r).Finite) :
    (∀ n, 0 < countAt G o D n) ∧
    ∃ h : ℝ, 0 ≤ h ∧ Tendsto (fun n : ℕ => Real.log (countAt G o D n) / n) atTop (𝓝 h) := by
  have hone (n : ℕ) : 1 ≤ countAt G o D n := by
    unfold countAt
    have hpos : 0 < (deckBall G o (n + 2 * D)).ncard := by
      apply (Set.ncard_pos (fin _)).mpr
      exact ⟨1, by change dist ((1 : G) • o) o < (n : ℝ) + 2 * D; rw [one_smul, dist_self]; positivity⟩
    exact_mod_cast hpos
  have pos (n : ℕ) := zero_lt_one.trans_le (hone n)
  have hsub : Subadditive (fun n => Real.log (countAt G o D n)) := by
    intro m n
    have hmul : countAt G o D (m + n) ≤ countAt G o D m * countAt G o D n := by
      unfold countAt
      have hle := (Set.ncard_le_ncard (deck_product cut hD net m n)
        (((fin _).prod (fin _)).image _)).trans (Set.ncard_image_le ((fin _).prod (fin _)))
      rw [Set.ncard_prod] at hle
      exact_mod_cast hle
    rw [← Real.log_mul (pos m).ne' (pos n).ne']
    exact Real.log_le_log (pos _) hmul
  have hn (n : ℕ) : 0 ≤ Real.log (countAt G o D n) / n :=
    div_nonneg (Real.log_nonneg (hone n)) (by positivity)
  have ht := hsub.tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; exact hn n⟩
  exact ⟨pos, hsub.lim, ge_of_tendsto ht (Eventually.of_forall hn), ht⟩

end Rates

section Volume

variable [Group G] [MulAction G X] [IsIsometricSMul G X]

/-- 只需在一个提升处选取等距邻域，便可给出同一纤维中不同点之间的统一距离下界。 -/
lemma separated {p : X → M} (hp : IsQuotientCoveringMap p G)
    (o : X) (loc : ∃ U ∈ 𝓝 o, Isometry (U.domRestrict p)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g k : G, g ≠ k → ρ ≤ dist (g • o) (k • o) := by
  obtain ⟨U, hU, hi⟩ := loc
  obtain ⟨ρ, hρ, hr⟩ := Metric.mem_nhds_iff.mp hU
  have := hp.isCancelSMul
  refine ⟨ρ, hρ, fun g k hne => le_of_not_gt fun h => hne ?_⟩
  have ha : dist ((k⁻¹ * g) • o) o < ρ := by
    rw [← dist_smul k, ← mul_smul, mul_inv_cancel_left]
    exact h
  have he : (k⁻¹ * g) • o = o := congrArg Subtype.val (hi.injective
    (a₁ := ⟨(k⁻¹ * g) • o, hr (mem_ball.mpr ha)⟩)
    (a₂ := ⟨o, mem_of_mem_nhds hU⟩) (hp.map_smul (k⁻¹ * g)))
  apply IsCancelSMul.right_cancel g k o
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (fun z => k • z) he

variable [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  (d : ℝ) [IsLocallyFiniteMeasure (μH[d] : Measure X)]

omit [ProperSpace X] [IsLocallyFiniteMeasure (μH[d] : Measure X)] in
lemma sum_vol (o : X) (A : Finset G) (r : ℝ) :
    ∑ g ∈ A, μH[d].real (ball (g • o) r) =
      (A.card : ℝ) * μH[d].real (ball o r) := by
  have eq (g : G) : μH[d].real (ball (g • o) r) = μH[d].real (ball o r) := by
    rw [measureReal_def, measureReal_def, ← Metric.smul_ball,
      hausdorffMeasure_smul g (Or.inr (MulAction.surjective g))]
  simp only [eq, Finset.sum_const, nsmul_eq_mul]

/-- 下界来自两两不交的小球，上界来自覆盖大球的有限个半径 D 的球。 -/
lemma volume_bounds {o : X} {D ε : ℝ}
    (net : ∀ z : X, ∃ g : G, dist z (g • o) < D)
    (fin : ∀ r, (deckBall G o r).Finite)
    (sep : ∀ g k : G, g ≠ k → ε + ε ≤ dist (g • o) (k • o))
    {s : Set X} (hs : ∀ g : G, ball (g • o) ε ⊆ s) (x : X) (r : ℝ)
    {m n : ℕ} (lo : (m : ℝ) + 2 * D + ε + dist o x ≤ r)
    (hi : r + D + dist o x ≤ (n : ℝ) + 2 * D) :
    countAt G o D m * μH[d].real (ball o ε) ≤ μH[d].real (ball x r ∩ s) ∧
    μH[d].real (ball x r ∩ s) ≤ countAt G o D n * μH[d].real (ball o D) := by
  classical
  let A (j : ℕ) := (fin (j + 2 * D)).toFinset
  have mem (j : ℕ) (g : G) : g ∈ A j ↔ dist (g • o) o < (j : ℝ) + 2 * D :=
    Set.Finite.mem_toFinset _
  have card (j : ℕ) : countAt G o D j = ((A j).card : ℝ) := by
    unfold countAt
    rw [Set.ncard_eq_toFinset_card _ (fin _)]
  have hvol : μH[d] (ball x r ∩ s) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  constructor
  · have hd : (↑(A m) : Set G).PairwiseDisjoint (fun g => ball (g • o) ε) :=
      fun g _ k _ hne => Metric.ball_disjoint_ball (sep g k hne)
    rw [card, ← sum_vol d o (A m),
      ← measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
        (fun _ _ => measure_ball_lt_top.ne)]
    apply measureReal_mono _ hvol
    refine iUnion₂_subset fun g hg z hz => ⟨?_, hs g hz⟩
    rw [mem_ball] at hz ⊢
    linarith [(mem m g).mp hg, dist_triangle z (g • o) o, dist_triangle z o x]
  · rw [card, ← sum_vol d o (A n)]
    apply le_trans _ (measureReal_biUnion_finset_le (μ := μH[d]) (A n)
      (fun g => ball (g • o) D))
    apply measureReal_mono
    · rintro z ⟨hz, -⟩
      obtain ⟨g, hg⟩ := net z
      refine mem_iUnion₂.mpr ⟨g, (mem n g).mpr ?_, mem_ball.mpr hg⟩
      rw [mem_ball] at hz
      rw [dist_comm (g • o)]
      linarith [dist_triangle o x z, dist_comm x z, dist_triangle o z (g • o)]
    · exact measure_biUnion_ne_top (μ := μH[d]) (f := fun g => ball (g • o) D)
        (A n).finite_toSet (fun _ _ => measure_ball_lt_top.ne)

end Volume

section Growth

variable [Group G] [MulAction G X] [IsIsometricSMul G X]
  [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  (n : ℕ) [IsLocallyFiniteMeasure (μH[(n : ℝ)] : Measure X)]
  [Measure.IsOpenPosMeasure (μH[(n : ℝ)] : Measure X)]

/-- 只要区域包含每个提升周围半径一致的小球，就可以对区域内的体积作同样的夹逼。 -/
lemma growth_region {o : X} {D ε h : ℝ} (hD : 0 < D) (hε : 0 < ε)
    (net : ∀ z : X, ∃ g : G, dist z (g • o) < D)
    (fin : ∀ r, (deckBall G o r).Finite)
    (sep : ∀ g k : G, g ≠ k → ε + ε ≤ dist (g • o) (k • o))
    (pos : ∀ j, 0 < countAt G o D j)
    (rate : Tendsto (fun j : ℕ => Real.log (countAt G o D j) / j) atTop (𝓝 h))
    {s : Set X} (hs : ∀ g : G, ball (g • o) ε ⊆ s) (x : X) :
    HasVolumeGrowth n s x h := by
  let μ : Measure X := μH[(n : ℝ)]
  let a := -(2 * D + ε + dist o x)
  let b := D + dist o x + 1
  let L (r : ℝ) := countAt G o D ⌊r + a⌋₊ * μ.real (ball o ε)
  let U (r : ℝ) := countAt G o D ⌊r + b⌋₊ * μ.real (ball o D)
  have bounds : ∀ᶠ r : ℝ in atTop,
      L r ≤ μ.real (ball x r ∩ s) ∧ μ.real (ball x r ∩ s) ≤ U r := by
    filter_upwards [eventually_ge_atTop (-a)] with r hr
    apply volume_bounds (n : ℝ) net fin sep hs x r
    · have hf := Nat.floor_le (show 0 ≤ r + a by linarith)
      dsimp [a] at *
      linarith
    · have hf := Nat.lt_floor_add_one (r + b)
      dsimp [b] at *
      linarith
  have volpos (t : ℝ) (ht : 0 < t) : 0 < μ.real (ball o t) :=
    ENNReal.toReal_pos (measure_ball_pos μ o ht).ne' measure_ball_lt_top.ne
  have lp (r : ℝ) : 0 < L r := mul_pos (pos _) (volpos _ hε)
  constructor
  · filter_upwards [bounds] with r hr
    have hp := (lp r).trans_le hr.1
    exact ⟨(ENNReal.toReal_pos_iff.mp hp).1, (ENNReal.toReal_pos_iff.mp hp).2⟩
  · have lim (c t : ℝ) (ht : 0 < t) :
        Tendsto (fun r : ℝ => Real.log (countAt G o D ⌊r + c⌋₊ * μ.real (ball o t)) / r)
          atTop (𝓝 h) := by
      simp only [Real.log_mul (pos _).ne' (volpos t ht).ne']
      exact shifted_rate (fun j => Real.log (countAt G o D j)) rate c _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim a ε hε) (lim b D hD)
    · filter_upwards [bounds, eventually_ge_atTop (0 : ℝ)] with r hr hpos
      exact div_le_div_of_nonneg_right (Real.log_le_log (lp r) hr.1) hpos
    · filter_upwards [bounds, eventually_ge_atTop (0 : ℝ)] with r hr hpos
      exact div_le_div_of_nonneg_right (Real.log_le_log ((lp r).trans_le hr.1) hr.2) hpos

/- 移动球心和所选提升时，覆盖变换的等距性给出与变换无关的半径误差上界。 -/
omit [MeasurableSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (μH[(n : ℝ)] : Measure X)]
    [Measure.IsOpenPosMeasure (μH[(n : ℝ)] : Measure X)] in
lemma growth_fiber {p : X → M} (hp : IsQuotientCoveringMap p G)
    {o : X} {D h : ℝ} (hD : 0 < D)
    (pos : ∀ j, 0 < countAt G o D j)
    (rate : Tendsto (fun j : ℕ => Real.log (countAt G o D j) / j) atTop (𝓝 h))
    (x : X) (b : M) : HasLiftGrowth p x b h := by
  obtain ⟨y, rfl⟩ := hp.surjective b
  have := hp.isCancelSMul
  let F : G → X := fun g => g • y
  have inj : Function.Injective F := fun _ _ he => IsCancelSMul.right_cancel _ _ y he
  let B (r : ℝ) := ball x r ∩ p ⁻¹' {p y}
  let A (j : ℕ) := F '' deckBall G o (j + 2 * D)
  have fin (j : ℕ) : (A j).Finite := (deck_finite hp o _).image F
  have card (j : ℕ) : ((A j).ncard : ℝ) = countAt G o D j := by
    unfold A countAt
    rw [Set.ncard_image_of_injective _ inj]
  let a := -(dist y o + dist o x + 2 * D)
  let c := dist o y + dist x o + 1
  have hi (r : ℝ) : B r ⊆ A ⌊r + c⌋₊ := by
    rintro z ⟨hz, he⟩
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp (show p z = p y from he)
    refine ⟨g, ?_, rfl⟩
    change dist (g • o) o < (⌊r + c⌋₊ : ℝ) + 2 * D
    have h₁ := dist_triangle (g • o) (g • y) o
    rw [dist_smul] at h₁
    have ht : r + (dist o y + dist x o + 1) < (⌊r + c⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith [mem_ball.mp hz, dist_triangle (g • y) x o]
  have hfin (r : ℝ) := (fin _).subset (hi r)
  have lo : ∀ᶠ r : ℝ in atTop, A ⌊r + a⌋₊ ⊆ B r := by
    filter_upwards [eventually_ge_atTop (-a)] with r hr
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨mem_ball.mpr ?_, hp.map_smul g⟩
    change dist (g • y) x < r
    change dist (g • o) o < (⌊r + a⌋₊ : ℝ) + 2 * D at hg
    have h₁ := dist_triangle (g • y) (g • o) x
    rw [dist_smul] at h₁
    have ht := Nat.floor_le (show 0 ≤ r + a by linarith)
    dsimp [a] at *
    linarith [dist_triangle (g • o) o x]
  have lim (v : ℝ) : Tendsto (fun r : ℝ => Real.log (countAt G o D ⌊r + v⌋₊) / r)
      atTop (𝓝 h) := by
    simpa only [add_zero] using shifted_rate (fun j => Real.log (countAt G o D j)) rate v 0
  have lower : ∀ᶠ r : ℝ in atTop, countAt G o D ⌊r + a⌋₊ ≤ ((B r).ncard : ℝ) := by
    filter_upwards [lo] with r hr
    rw [← card]
    exact_mod_cast Set.ncard_le_ncard hr (hfin r)
  refine ⟨hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim a) (lim c) ?_ ?_⟩
  · filter_upwards [lower, eventually_ge_atTop (0 : ℝ)] with r hr hr0
    exact div_le_div_of_nonneg_right (Real.log_le_log (pos _) hr) hr0
  · filter_upwards [lower, eventually_ge_atTop (0 : ℝ)] with r hr hr0
    apply div_le_div_of_nonneg_right _ hr0
    apply Real.log_le_log ((pos _).trans_le hr)
    rw [← card]
    exact_mod_cast Set.ncard_le_ncard (hi r) (fin _)

lemma growth_near_lifts [CompactSpace M] {p : X → M} (hp : IsQuotientCoveringMap p G)
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, Isometry (U.domRestrict p))
    (cut : CanCut X) (S : Set M) (hS : S.Nonempty) :
    ∃ h : ℝ, 0 ≤ h ∧ ∀ x : X, HasVolumeGrowth n Set.univ x h ∧
      (∀ b : M, HasLiftGrowth p x b h) ∧
      ∀ δ : ℝ, 0 < δ → HasVolumeGrowth n (thickening δ (p ⁻¹' S)) x h := by
  obtain ⟨y, hy⟩ := hS
  obtain ⟨o, rfl⟩ := hp.surjective y
  obtain ⟨D, hD, net⟩ := orbit_net hp o
  have fin := deck_finite hp o
  obtain ⟨pos, h, hh, rate⟩ := deck_rate hD cut net fin
  obtain ⟨ρ, hρ, sep⟩ := separated hp o (loc o)
  have grow (x : X) (δ : ℝ) (hd : 0 < δ) (s : Set X)
      (hs : ∀ g : G, ball (g • o) δ ⊆ s) : HasVolumeGrowth n s x h := by
    let ε := min δ (ρ / 2)
    have hε : 0 < ε := lt_min hd (by positivity)
    refine growth_region n hD hε net fin ?_ pos rate ?_ x
    · intro g k hg
      exact le_trans (by dsimp [ε]; linarith [min_le_right δ (ρ / 2)]) (sep g k hg)
    · exact fun g => (ball_subset_ball (min_le_left _ _)).trans (hs g)
  refine ⟨h, hh, fun x => ⟨grow x 1 one_pos _ (fun _ => subset_univ _),
    growth_fiber hp hD pos rate x, ?_⟩⟩
  intro δ hd
  apply grow x δ hd
  intro g
  apply ball_subset_thickening
  rw [mem_preimage, hp.map_smul]
  exact hy

end Growth

section Charts

/- 下列局部估计把 Mathlib/Geometry/Manifold/Riemannian/Basic.lean 的线段和短路径论证
推广到两个端点都可变的情形，从而在边界附近也可比较 Hausdorff 测度。
原论证版权归 Sébastien Gouëzel (2025) 所有，采用 Apache 2.0 许可。 -/

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X] [IsManifold I 1 X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]

set_option maxHeartbeats 800000 in
lemma inverse_chart_lipschitz (x : X) :
    ∃ (C : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith C (extChartAt I x).symm
      (ball (extChartAt I x x) r ∩ range I) := by
  let := normedAddCommGroupTangentSpaceVectorSpace (E := E)
  let := normedSpaceTangentSpaceVectorSpace (E := E)
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt I x
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x) hC)
  refine ⟨C, r, hr, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := (extChartAt I x).symm ∘ η
  have hseg : MapsTo η (Icc 0 1) (ball (extChartAt I x x) r ∩ range I) := by
    simp only [mapsTo_iff_image_subset, η, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap]
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hu hv
  have him : MapsTo η (Icc 0 1) (extChartAt I x).target :=
    fun _ ht => (h (hseg ht)).1
  have hη : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  rw [IsRiemannianManifold.out (I := I)]
  have hdist : riemannianEDist I ((extChartAt I x).symm u) ((extChartAt I x).symm v) ≤
      pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp hη him
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply hdist.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have he : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (him ht)
    · exact hη.mdifferentiableOn one_ne_zero t ht
    · exact fun _ hs => (hseg hs).2
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  rw [he, ContinuousLinearMap.comp_apply]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  apply mul_le_mul' (le_of_lt (h (hseg ht)).2)
  simp only [mfderivWithin_eq_fderivWithin]
  exact le_of_eq rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace X] [BorelSpace X]

include I in
lemma locally_finite :
    IsLocallyFiniteMeasure (μH[(Module.finrank ℝ E : ℝ)] : Measure X) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨C, r, hr, h⟩ := inverse_chart_lipschitz I x
  let V := ball (extChartAt I x x) r ∩ range I
  have hV : V ∈ 𝓝[range I] (extChartAt I x x) :=
    Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩
  refine ⟨(extChartAt I x).symm '' V, ?_, ?_⟩
  · have hpre := extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) hV
    apply mem_of_superset (inter_mem hpre (extChartAt_source_mem_nhds (I := I) x))
    exact fun z hz => ⟨extChartAt I x z, hz.1, (extChartAt I x).left_inv hz.2⟩
  · apply lt_of_le_of_lt (h.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ))
      (by positivity))
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 1200000 in
lemma chart_lipschitz (x : X) :
    ∃ (C : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith C (extChartAt I x) (ball x r) := by
  let := normedAddCommGroupTangentSpaceVectorSpace (E := E)
  let := normedSpaceTangentSpaceVectorSpace (E := E)
  obtain ⟨C, hCp, hC⟩ := eventually_enorm_mfderiv_extChartAt_lt I x
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (chart_source_mem_nhds H x) hC)
  refine ⟨C, r / 4, by positivity, ?_⟩
  intro u hu v hv
  rw [mem_ball] at hu hv
  by_contra! hn
  have hdist : riemannianEDist I u v <
      min (ENNReal.ofReal (r / 2)) (edist (extChartAt I x u) (extChartAt I x v) / C) := by
    rw [← IsRiemannianManifold.out]
    apply lt_min
    · rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith [dist_triangle u x v, dist_comm x v]
    · rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top),
        mul_comm]
      exact hn
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hdist
  obtain ⟨hlr, hlC⟩ := lt_min_iff.mp hl
  have stay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ ball x r := by
    have he : edist u (γ t) < ENNReal.ofReal (r / 2) := by
      rw [IsRiemannianManifold.out (I := I)]
      exact lt_of_le_of_lt
        (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1)
        ((pathELength_mono le_rfl ht.2).trans_lt hlr)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at he
    rw [mem_ball, dist_comm]
    linarith [dist_triangle x u (γ t), dist_comm x u]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top),
    mul_comm] at hlC
  apply (not_le_of_gt hlC)
  let f := extChartAt I x ∘ γ
  have hf : CMDiff[Icc 0 1] 1 f :=
    contMDiffOn_extChartAt.comp (I' := I) (t := (chartAt H x).source) hγ
      (fun t ht => (h (stay t ht)).1)
  have hdiff := contMDiffOn_iff_contDiffOn.mp hf
  calc
    edist (extChartAt I x u) (extChartAt I x v) = ‖f 1 - f 0‖ₑ := by
      rw [edist_comm, edist_eq_enorm_sub]
      simp [f, h0, h1]
    _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin f (Icc 0 1) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hdiff zero_le_one
    _ = ∫⁻ t in Icc 0 1, ‖mfderiv[Icc 0 1] f t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ C * pathELength I γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have he : mfderiv[Icc 0 1] f t =
          (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact mdifferentiableAt_extChartAt (h (stay t ht)).1
        · exact hγ.mdifferentiableOn one_ne_zero _ ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht
      rw [he, ContinuousLinearMap.comp_apply]
      exact (ContinuousLinearMap.le_opENorm _ _).trans
        (mul_le_mul_left (le_of_lt (h (stay t ht)).2) _)

include I in
lemma open_positive :
    Measure.IsOpenPosMeasure (μH[(Module.finrank ℝ E : ℝ)] : Measure X) := by
  constructor
  rintro W hW ⟨x, hx⟩ hzero
  obtain ⟨C, r, hr, h⟩ := chart_lipschitz I x
  let V := ball x r ∩ W
  have hV : V ∈ 𝓝 x := inter_mem (ball_mem_nhds x hr) (hW.mem_nhds hx)
  have hm : (extChartAt I x) '' V ∈ 𝓝[range I] (extChartAt I x x) := by
    rw [← map_extChartAt_nhds]
    exact image_mem_map hV
  obtain ⟨t, ht, hi⟩ := Metric.mem_nhdsWithin_iff.mp hm
  have hcl := I.range_subset_closure_interior (show extChartAt I x x ∈ range I from
    extChartAt_target_subset_range x (mem_extChartAt_target x))
  have hne := Metric.mem_closure_iff.mp hcl t ht
  obtain ⟨y, hy, hxy⟩ := hne
  have hopen : (interior ((extChartAt I x) '' V)).Nonempty := by
    refine ⟨y, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset (inter_mem (isOpen_ball.mem_nhds (mem_ball.mpr
      (show dist y (extChartAt I x x) < t by rwa [dist_comm])))
      (mem_interior_iff_mem_nhds.mp hy)) hi
  have hpos := Measure.measure_pos_of_nonempty_interior
    (μH[(Module.finrank ℝ E : ℝ)] : Measure E) hopen
  have hz : μH[(Module.finrank ℝ E : ℝ)] V = 0 := measure_mono_null inter_subset_right hzero
  have hle := (h.mono (show V ⊆ ball x r from inter_subset_left)).hausdorffMeasure_image_le
    (d := (Module.finrank ℝ E : ℝ)) (by positivity)
  rw [hz, mul_zero] at hle
  exact (not_le_of_gt hpos) hle

end Charts

section Deck

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H X]
  [RiemannianBundle (fun x : X => TangentSpace I x)] [IsRiemannianManifold I X]

/- 把路径细分到局部等距邻域中，再把每段的端点距离与路径长度比较。 -/
include I in
lemma deck_nonexpanding {p : X → M}
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, Isometry (U.domRestrict p))
    (f : X → X) (hf : Continuous f) (he : ∀ x, p (f x) = p x) (x y : X) :
    edist (f x) (f y) ≤ edist x y := by
  choose V hV hIso using loc
  let U (z : X) := interior (V z ∩ f ⁻¹' V (f z))
  have hu (z : X) : z ∈ U z :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (hV z) (hf.continuousAt (hV (f z))))
  have hlocal (z : X) {a b : X} (ha : a ∈ U z) (hb : b ∈ U z) :
      edist (f a) (f b) = edist a b := by
    have ha' : a ∈ V z ∩ f ⁻¹' V (f z) := interior_subset ha
    have hb' : b ∈ V z ∩ f ⁻¹' V (f z) := interior_subset hb
    have e₁ : edist (p (f a)) (p (f b)) = edist (f a) (f b) :=
      hIso (f z) ⟨_, ha'.2⟩ ⟨_, hb'.2⟩
    rw [← e₁, he, he]
    exact hIso z ⟨a, ha'.1⟩ ⟨b, hb'.1⟩
  by_contra! hlt
  rw [IsRiemannianManifold.out (I := I) x y] at hlt
  obtain ⟨γ, hx, hy, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hlt
  let η : unitInterval → X := fun u => γ u
  have hc : Continuous η := continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  obtain ⟨t, t0, mono, ⟨N, hN⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun z => η ⁻¹' U z) (fun _ => isOpen_interior.preimage hc)
      (fun u _ => mem_iUnion.mpr ⟨η u, hu _⟩)
  have bound (n : ℕ) : edist (f x) (f (η (t n))) ≤ pathELength I γ 0 (t n) := by
    induction n with
    | zero => simp [t0, η, hx]
    | succ n ih =>
      have ht : t n ≤ t (n + 1) := mono (Nat.le_succ _)
      obtain ⟨z, hz⟩ := sub n
      have e := hlocal z (a := η (t n)) (b := η (t (n + 1)))
        (hz (left_mem_Icc.mpr ht)) (hz (right_mem_Icc.mpr ht))
      apply le_trans (edist_triangle _ (f (η (t n))) _)
      rw [e, ← pathELength_add (t n).property.1 (show (t n : ℝ) ≤ t (n+1) from ht)]
      apply add_le_add ih
      rw [IsRiemannianManifold.out (I := I)]
      exact riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc (t n).property.1 (t (n+1)).property.2)) rfl rfl ht
  exact (not_le_of_gt hl) (by simpa [hN N le_rfl, η, hy] using bound N)

def deckGroup (p : X → M) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x, p (f x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro f g hf hg x
    exact (hf (g x)).trans (hg x)
  inv_mem' := by
    intro f hf x
    change p (f.symm x) = p x
    simpa using (hf (f.symm x)).symm

abbrev deckAction (p : X → M) : MulAction (deckGroup p) X where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : X → M}

/-- 交换指定的两个提升，分别提升投影映射。提升的唯一性给出互逆的同胚。 -/
lemma deck_transitive (hp : IsCoveringMap p) {x y : X} (h : p y = p x) :
    ∃ e : X ≃ₜ X, (∀ z, p (e z) = p z) ∧ e x = y := by
  let P : C(X, M) := ⟨p, hp.continuous⟩
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hp.existsUnique_continuousMap_lifts P x y h
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := hp.existsUnique_continuousMap_lifts P y x h.symm
  have ef (z : X) : p (f z) = p z := congrFun hf' z
  have eg (z : X) : p (g z) = p z := congrFun hg' z
  have hgf : g ∘ f = id := hp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
    (funext fun z => (eg (f z)).trans (ef z)) x (by simp [hf, hg])
  have hfg : f ∘ g = id := hp.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
    (funext fun z => (ef (g z)).trans (eg z)) y (by simp [hf, hg])
  exact ⟨⟨⟨f, g, congrFun hgf, congrFun hfg⟩, f.continuous, g.continuous⟩, ef, hf⟩

omit [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] in
include I in
lemma deck_isometric (loc : ∀ x : X, ∃ U ∈ 𝓝 x, Isometry (U.domRestrict p)) :
    let := deckAction p
    IsIsometricSMul (deckGroup p) X := by
  let := deckAction p
  constructor
  intro g x y
  refine le_antisymm (deck_nonexpanding I loc g.val g.val.continuous g.property x y) ?_
  have h := deck_nonexpanding I loc (g⁻¹).val (g⁻¹).val.continuous (g⁻¹).property
    (g • x) (g • y)
  change edist (g⁻¹ • g • x) (g⁻¹ • g • y) ≤ _ at h
  simpa only [inv_smul_smul] using h

lemma deck_quotient (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    let := deckAction p
    IsQuotientCoveringMap p (deckGroup p) := by
  let := deckAction p
  have hc : ContinuousConstSMul (deckGroup p) X := ⟨fun g => g.val.continuous⟩
  have hcan : IsCancelSMul (deckGroup p) X := by
    constructor
    intro f g x he
    have heq : (f.val : X → X) = g.val :=
      hp.eq_of_comp_eq f.val.continuous g.val.continuous
        (funext fun z => (f.property z).trans (g.property z).symm) x he
    exact Subtype.ext (Homeomorph.ext (congrFun heq))
  refine (isQuotientCoveringMap_iff_isCoveringMap_and p (deckGroup p)).mpr
    ⟨hp, hs, hc, hcan, ?_⟩
  intro y x
  constructor
  · intro h
    obtain ⟨g, hg, hx⟩ := deck_transitive hp h
    exact ⟨⟨g, hg⟩, hx⟩
  · rintro ⟨g, rfl⟩
    exact g.property x

end Deck

/-- 从像中一点出发提升路径，便能到达底空间任意给定点的纤维。 -/
lemma onto {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
    [Nonempty X] {p : X → M} (hp : IsCoveringMap p) : Function.Surjective p := by
  intro y
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : riemannianEDist I (p x) y < ⊤ := by
    rw [← IsRiemannianManifold.out]
    exact edist_lt_top _ _
  obtain ⟨γ, h0, h1, hc, -⟩ := exists_lt_of_riemannianEDist_lt h
  let η : C(unitInterval, M) :=
    ⟨fun u => γ u, continuousOn_iff_continuous_domRestrict.mp hc.continuousOn⟩
  obtain ⟨Γ, hΓ, -⟩ := hp.exists_path_lifts η x h0
  exact ⟨Γ 1, (congrFun hΓ 1).trans h1⟩

section Properness

/-- 由底空间紧致性在覆盖空间中选取统一的正半径，使该半径的所有闭球都紧致。 -/
lemma compact_radius {G : Type} [Group G] [MulAction G X] [IsIsometricSMul G X]
    [LocallyCompactSpace X] [CompactSpace M] {p : X → M}
    (hp : IsQuotientCoveringMap p G) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, IsCompact (closedBall x r) := by
  let R := {r : ℝ // 0 < r}
  have : Nonempty R := ⟨⟨1, one_pos⟩⟩
  let U (r : R) := interior {m : M | ∀ x, p x = m → IsCompact (closedBall x r.val)}
  have hm {a b : R} (hab : a.val ≤ b.val) : U b ⊆ U a := by
    apply interior_mono
    intro m h x hx
    exact (h x hx).of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hab)
  have hd : Directed (· ⊆ ·) U := by
    intro a b
    exact ⟨⟨min a.val b.val, lt_min a.property b.property⟩,
      hm (min_le_left _ _), hm (min_le_right _ _)⟩
  have hcov : univ ⊆ ⋃ r, U r := by
    intro m _
    obtain ⟨x, rfl⟩ := hp.surjective m
    obtain ⟨r, hr, hc⟩ := Metric.exists_isCompact_closedBall x
    refine mem_iUnion.mpr ⟨⟨r / 2, half_pos hr⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    have ho := (IsQuotientCoveringMap.isCoveringMap p G hp).isOpenMap _
      (isOpen_ball (x := x) (ε := r / 2))
    apply mem_of_superset (ho.mem_nhds (mem_image_of_mem _ (mem_ball_self (half_pos hr))))
    rintro _ ⟨z, hz, rfl⟩ w hw
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hw
    change IsCompact (closedBall (g • z) (r / 2))
    rw [← Metric.smul_closedBall]
    apply IsCompact.smul
    apply hc.of_isClosed_subset isClosed_closedBall
    apply closedBall_subset_closedBall'
    linarith [mem_ball.mp hz]
  obtain ⟨r, h⟩ := isCompact_univ.elim_directed_cover U (fun _ => isOpen_interior) hcov hd
  exact ⟨r.val, r.property, fun x => (interior_subset (h (mem_univ (p x)))) x rfl⟩

/-- 利用内蕴距离的切分性质，以固定步长逐次扩大紧致闭球。 -/
lemma proper_of_cut [Nonempty X] (cut : CanCut X)
    {r : ℝ} (hr : 0 < r) (hc : ∀ x : X, IsCompact (closedBall x r)) : ProperSpace X := by
  obtain ⟨o⟩ := ‹Nonempty X›
  let a := r / 3
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ) * a) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const ha
  apply ProperSpace.of_seq_closedBall (x := o) ht
  apply Eventually.of_forall
  intro n
  induction n with
  | zero =>
    exact (hc o).of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (by simp [a]; linarith))
  | succ n ih =>
    obtain ⟨A, -, hA, hcover⟩ := ih.finite_cover_balls ha
    apply (hA.isCompact_biUnion (f := fun z => closedBall z r)
      (fun z _ => hc z)).of_isClosed_subset isClosed_closedBall
    intro y hy
    rw [mem_closedBall, dist_comm, Nat.cast_succ] at hy
    obtain ⟨z, hz, hzy⟩ := cut o y ((n + 1 : ℝ) * a) (2 * a)
      (by positivity) (by positivity) (by linarith)
    have hzo : z ∈ closedBall o ((n + 1 : ℝ) * a) :=
      mem_closedBall.mpr (by rwa [dist_comm])
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hcover hzo)
    refine mem_iUnion₂.mpr ⟨w, hw, mem_closedBall.mpr ?_⟩
    have har : r = 3 * a := by unfold a; ring
    linarith [dist_triangle y z w, dist_comm y z, mem_ball.mp hzw]

end Properness
end BoundaryEntropy

open BoundaryEntropy

theorem OMA.solution : type_of% @OMA.S_mo_69395_c2.main := by
  intro n _ M _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ _ p hb hp loc
  have hfin : IsLocallyFiniteMeasure (μH[(n : ℝ)] : Measure X) := by
    simpa using locally_finite (X := X) (𝓡∂ n)
  have hpos : Measure.IsOpenPosMeasure (μH[(n : ℝ)] : Measure X) := by
    simpa using open_positive (X := X) (𝓡∂ n)
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace n) X
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  let := deckAction p
  have hi : IsIsometricSMul (deckGroup p) X := deck_isometric (𝓡∂ n) loc
  have hq : IsQuotientCoveringMap p (deckGroup p) := deck_quotient hp (onto (𝓡∂ n) hp)
  have cut : CanCut X := cut_riemannian (𝓡∂ n)
  obtain ⟨r, hr, hc⟩ := compact_radius hq
  have : ProperSpace X := proper_of_cut cut hr hc
  exact growth_near_lifts n hq loc cut _ hb
