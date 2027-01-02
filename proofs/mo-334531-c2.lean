import OMAStatements.S_mo_334531_c2
open OMA.S_mo_334531_c2 MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace AtomicExample

private def e : ℝ ≃ᵢ E 1 where
  toFun x := EuclideanSpace.single 0 x
  invFun x := x 0
  left_inv x := by simp
  right_inv x := by
    ext i
    fin_cases i
    simp
  isometry_toFun := Isometry.of_dist_eq fun x y => by simp

@[simp] private lemma ez : e 0 = 0 := by
  change EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0
  simp

private def t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def c := e 1
private def u (n : ℕ) := e (1 + t n)

private lemma tp (n : ℕ) : 0 < t n := by unfold t; positivity
private lemma emb : MeasurableEmbedding u where
  injective := by
    intro i j h
    have ht : t i = t j := add_left_cancel (e.injective h)
    simpa [t] using ht
  measurable := measurable_of_countable _
  measurableSet_image' := fun s _ => ((Set.to_countable s).image u).measurableSet

private def μ : Measure (E 1) :=
  Measure.dirac 0 + Measure.dirac c + Measure.count.map u

private instance : SigmaFinite μ := by
  have : SigmaFinite (Measure.count.map u) := emb.sigmaFinite_map
  unfold μ
  infer_instance

private def K (i : ℕ) := Metric.closedBall (0 : E 1) ((i : ℝ) + 2)

private lemma compactK (i : ℕ) : IsCompact (K i) := isCompact_closedBall _ _
private lemma cover : (⋃ i, K i) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
  exact mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr (by linarith)⟩

private lemma integral (F : E 1 → ℝ≥0∞) :
    (∫⁻ x, F x ∂μ) = F 0 + F c + ∑' n, F (u n) := by
  rw [μ, lintegral_add_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, emb.lintegral_map, lintegral_count]

private lemma onBall (F : E 1 → ℝ≥0∞) :
    (∫⁻ x in K 0, F x ∂μ) = F 0 + F c + ∑' n, F (u n) := by
  have h (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2) : e r ∈ K 0 := by
    apply Metric.mem_closedBall.mpr
    rw [← ez, e.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hr]
    simpa
  have h0 : (0 : E 1) ∈ K 0 := ez ▸ h 0 le_rfl (by norm_num)
  have hc : c ∈ K 0 := h 1 (by norm_num) (by norm_num)
  have hu (n : ℕ) : u n ∈ K 0 := by
    have ht : t n ≤ 1 := by
      unfold t
      exact div_le_self (by norm_num) (by simp)
    exact h _ (by linarith [tp n]) (by linarith)
  rw [← lintegral_indicator (compactK 0).measurableSet, integral]
  simp only [indicator_of_mem h0, indicator_of_mem hc, indicator_of_mem (hu _)]

private lemma localOfSum {Y : Type} [MetricSpace Y] [MeasurableSpace Y] {f : E 1 → Y}
    (hf : Measurable f) (hs : Summable fun n => dist (f (u n)) (f 0)) :
    Local μ 0 1 f := by
  refine ⟨hf, fun C _ => lt_of_le_of_lt (setLIntegral_le_lintegral C _) ?_⟩
  simp only [ENNReal.rpow_one, integral, edist_self, zero_add]
  apply ENNReal.add_lt_top.mpr
  refine ⟨edist_lt_top _ _, ?_⟩
  simp_rw [edist_dist]
  exact lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top

private lemma sumOfLocal {Y : Type} [MetricSpace Y] [MeasurableSpace Y] {f : E 1 → Y}
    (hf : Local μ 0 1 f) : Summable fun n => dist (f (u n)) (f 0) := by
  have h := hf.2 _ (compactK 0)
  simp only [ENNReal.rpow_one, onBall] at h
  have hs := ENNReal.summable_toReal (ENNReal.add_lt_top.mp h).2.ne
  simpa only [← dist_edist] using hs

private def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    (Odd.strictMono_pow (by decide : Odd 3)) (by
      intro y
      rcases le_total 0 y with h | h
      · exact ⟨_, Real.rpow_inv_natCast_pow h (by decide : 3 ≠ 0)⟩
      · refine ⟨-((-y) ^ ((3 : ℕ) : ℝ)⁻¹), ?_⟩
        dsimp only
        rw [Odd.neg_pow (by decide : Odd 3), Real.rpow_inv_natCast_pow (neg_nonneg.mpr h)
          (by decide : 3 ≠ 0), neg_neg])).toHomeomorph

private def b := e.symm.toHomeomorph.trans cube

@[simp] private lemma be (r : ℝ) : b (e r) = r ^ 3 := by
  change (e.symm (e r)) ^ 3 = _
  simp

private lemma cz : c ≠ 0 := by
  rw [← ez]
  exact e.injective.ne one_ne_zero

private lemma uz (n : ℕ) : u n ≠ 0 := by
  rw [← ez]
  exact e.injective.ne (by linarith [tp n] : 1 + t n ≠ 0)

private lemma uc (n : ℕ) : u n ≠ c :=
  e.injective.ne (by linarith [tp n] : 1 + t n ≠ 1)

private lemma bz : b 0 = 0 := by simpa using be 0

/- On the sequence of atoms the values are reciprocal cubes. In Euclidean
coordinates the inverse chart takes cube roots, destroying local integrability. -/
private lemma noTransport : ¬ QuestionOne := by
  intro yes
  obtain ⟨H, hH⟩ := yes (E 1) ℝ 1 1 one_pos one_pos 0 0 (Homeomorph.refl _) b
    rfl bz μ K compactK cover 1 le_rfl
  let f : E 1 → ℝ := fun x => if x = 0 then 0 else (e.symm x - 1) ^ 3
  have fz : f 0 = 0 := by simp [f]
  have fu (n : ℕ) : f (u n) = t n ^ 3 := by
    simp only [f, if_neg (uz n)]
    simp only [u, IsometryEquiv.symm_apply_apply, add_sub_cancel_left]
  have hf : Local μ 0 1 f := by
    apply localOfSum
    · exact Measurable.ite (measurableSet_singleton _) measurable_const
        ((e.symm.continuous.measurable.sub measurable_const).pow_const _)
    · have hs := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
      apply hs.congr
      intro n
      rw [fu, fz, Real.dist_eq, sub_zero, abs_of_pos (pow_pos (tp n) _)]
      simp [t]
  obtain ⟨hl, _⟩ := hH ⟨f, hf⟩
  change Local (μ.map id) 0 1 (fun x => b.symm (f x)) at hl
  rw [Measure.map_id] at hl
  have hs := sumOfLocal hl
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply hs.congr
  intro n
  have hz : b.symm 0 = 0 := b.symm_apply_eq.mpr bz.symm
  rw [fu, fz, hz, ← be, Homeomorph.symm_apply_apply, ← ez, e.dist_eq,
    Real.dist_eq, sub_zero, abs_of_pos (tp n)]
  simp [t]

private lemma coupled (g : Rep (Y := ℝ) μ 0 1) (hg : Continuous g.val) :
    g.val c = g.val 0 := by
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto u atTop (𝓝 c) := by
    have ht' : Tendsto (fun n => 1 + t n) atTop (𝓝 1) := by
      simpa using ht.const_add 1
    exact (e.continuous.tendsto _).comp ht'
  exact dist_eq_zero.mp (tendsto_nhds_unique
    (((hg.tendsto _).comp hu).dist (tendsto_const_nhds (x := g.val 0)))
    (sumOfLocal g.property).tendsto_atTop_zero)

/- A spike at the limit atom cannot be approximated, since both the
limit and the base point have unit mass. -/
private lemma noDensity : ¬ QuestionTwo := by
  intro yes
  have ha := yes (E 1) ℝ 1 1 one_pos one_pos 0 0 (Homeomorph.refl _) b
    rfl bz μ K compactK cover 1 le_rfl
  let f : E 1 → ℝ := fun x => if x = c then 1 else 0
  have fz : f 0 = 0 := if_neg cz.symm
  have fc : f c = 1 := if_pos rfl
  have hf : Local μ 0 1 f := by
    apply localOfSum
    · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
    · have fu (n : ℕ) : f (u n) = 0 := if_neg (uc n)
      simp [fu, fz]
  obtain ⟨g, hg, hclose⟩ := ha ⟨f, hf⟩ (1/2) (ENNReal.div_pos one_ne_zero (by norm_num))
  have hlow : 1 ≤ edist (f 0) (g.val 0) + edist (f c) (g.val c) := by
    rw [fz, fc, coupled g hg, edist_comm (1 : ℝ)]
    simpa [edist_dist] using edist_triangle (0 : ℝ) (g.val 0) 1
  apply hclose.not_ge
  change (1/2 : ℝ≥0∞) ≤ cost μ K 1 f g.val
  unfold cost
  refine le_trans ?_ (ENNReal.le_tsum 0)
  simp only [zero_add, pow_one, div_one, ENNReal.rpow_one, onBall]
  rw [min_eq_left (hlow.trans (le_self_add)), mul_one]

end AtomicExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334531_c2.main) :=
  fun h => h.elim AtomicExample.noTransport AtomicExample.noDensity
