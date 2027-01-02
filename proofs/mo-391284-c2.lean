import OMAStatements.S_mo_391284_c2

open OMA.S_mo_391284_c2 MeasureTheory Set Filter Topology TopologicalSpace
noncomputable section

namespace BVDual

/-! L¹ 可分。把测试泛函按其在 L¹ 上的算子范数分层，每层的弱星拓扑可度量。
因此可以在限制到非可分的 BV 空间之前，先取一列稠密的测试泛函。 -/

section Selection
variable {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]

private theorem separablePart (s : Set (WeakDual ℝ X)) : SeparableSpace s := by
  let K (n : ℕ) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) (n : ℝ)
  let U (n : ℕ) := {x : K n // x.val ∈ s}
  let e (n : ℕ) : U n → s := fun x => ⟨x.val.val, x.property⟩
  have sep (n : ℕ) : TopologicalSpace.IsSeparable (range (e n)) := by
    have hc : IsCompact (K n) := WeakDual.isCompact_closedBall _ _
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp hc
    let : MetrizableSpace (K n) := WeakDual.metrizable_of_isCompact ℝ X _ hc
    let : MetricSpace (K n) := metrizableSpaceMetric (K n)
    let : SecondCountableTopology (K n) := EMetric.secondCountable_of_sigmaCompact _
    exact isSeparable_range (f := e n)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  apply isSeparable_univ_iff.mp
  refine (TopologicalSpace.IsSeparable.iUnion sep).mono ?_
  intro x _
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x.val.toStrongDual‖
  have h : x.val ∈ K n := by simpa [K, Metric.mem_closedBall] using hn
  exact mem_iUnion.mpr ⟨n, ⟨⟨⟨x.val, h⟩, x.property⟩, rfl⟩⟩

private theorem selectSeq [Nonempty I] (f : I → WeakDual ℝ X) :
    ∃ s : ℕ → I, ∀ i, f i ∈ closure (range fun n => f (s n)) := by
  let : SeparableSpace (range f) := separablePart _
  let : Nonempty (range f) := Set.range_nonempty f |>.to_subtype
  let t := denseSeq (range f)
  choose s hs using fun n => (t n).property
  refine ⟨s, fun i => ?_⟩
  have h : (⟨f i, mem_range_self i⟩ : range f) ∈ closure (range t) :=
    denseRange_denseSeq _ _
  refine closure_mono ?_ (mem_closure_image (f := @Subtype.val _ (· ∈ range f))
    continuous_subtype_val.continuousAt h)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, hs n⟩

end Selection

/-! 在代数对偶上用逐点收敛拓扑。分离泛函必为某个 BV 函数处的取值。 -/
section Representation
variable {V X I : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private abbrev pairing (V : Type) [AddCommGroup V] [Module ℝ V] :=
  (LinearMap.id : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] ℝ))

private def restrictTo (j : V →ₗ[ℝ] X) (f : WeakDual ℝ X) : WeakBilin (pairing V) :=
  f.toStrongDual.toLinearMap.comp j

private theorem unitLimit (j : V →ₗ[ℝ] X) (f : I → WeakDual ℝ X) (s : ℕ → I)
    (hd : ∀ i, f i ∈ closure (range fun n => f (s n)))
    (hc : ∀ i k, ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b + c = 1 →
      ∃ r, ∀ x, f r x = b * f i x + c * f k x)
    (T : V →ₗ[ℝ] ℝ)
    (ht : ∀ u : V, ∀ b : ℝ, (∀ i, f i (j u) ≤ b) → T u ≤ b) :
    ∃ p : Ultrafilter ℕ, ∀ u, Tendsto (fun n => f (s n) (j u)) (p : Filter ℕ) (𝓝 (T u)) := by
  let S := range fun i => restrictTo j (f i)
  let D := fun n => restrictTo j (f (s n))
  have hconv : Convex ℝ S := by
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ b c hb hc' hbc
    obtain ⟨r, hr⟩ := hc i k b c hb hc' hbc
    refine ⟨r, ?_⟩
    change (f r).toStrongDual.toLinearMap.comp j =
      b • (f i).toStrongDual.toLinearMap.comp j + c • (f k).toStrongDual.toLinearMap.comp j
    exact LinearMap.ext fun x => hr (j x)
  let t : WeakBilin (pairing V) := T
  have hmem : t ∈ closure S := by
    by_contra hn
    obtain ⟨L, b, hl, hlt⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hn
    obtain ⟨u, rfl⟩ := LinearMap.dualEmbedding_surjective (pairing V) L
    exact (not_lt_of_ge (ht u b fun i =>
      (hl _ (subset_closure (mem_range_self i))).le)) hlt
  have he : Continuous (restrictTo j) :=
    WeakBilin.continuous_of_continuous_eval _ fun u => WeakDual.eval_continuous (j u)
  have hsub : S ⊆ closure (range D) := by
    rintro _ ⟨i, rfl⟩
    refine closure_mono ?_ (mem_closure_image he.continuousAt (hd i))
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  have hcl : MapClusterPt t ⊤ D := by
    rw [MapClusterPt, Filter.map_top, ← mem_closure_iff_clusterPt]
    exact closure_minimal hsub isClosed_closure hmem
  obtain ⟨p, -, hp⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  exact ⟨p, (WeakBilin.tendsto_iff_forall_eval_tendsto (pairing V)
    (fun _ _ h => h)).mp hp⟩

private theorem boundedLimit (p : Ultrafilter ℕ) (z : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, |z n| ≤ C) :
    ∃ t, Tendsto z (p : Filter ℕ) (𝓝 t) ∧ |t| ≤ C := by
  have hm : Icc (-C) C ∈ p.map z :=
    show ∀ᶠ n in (p : Filter ℕ), z n ∈ Icc (-C) C from
      Eventually.of_forall fun n => abs_le.mp (h n)
  obtain ⟨x, hx, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hlim, abs_le.mpr hx⟩

private theorem characterize [SeparableSpace X] [Nonempty I]
    (j : V →ₗ[ℝ] X) (f : I → WeakDual ℝ X) (N : V → ℝ)
    (hc : ∀ i k, ∀ b c : ℝ, 0 ≤ b → 0 ≤ c → b + c = 1 →
      ∃ r, ∀ x, f r x = b * f i x + c * f k x)
    (hb : ∀ u i, |f i (j u)| ≤ N u)
    (hs : ∀ u b, (∀ i, f i (j u) ≤ b) → N u ≤ b) :
    ∃ (s : ℕ → I) (L : Ultrafilter ℕ → V → ℝ),
      (∀ (p : Ultrafilter ℕ) (u : V),
        Tendsto (fun n => f (s n) (j u)) (p : Filter ℕ) (𝓝 (L p u))) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ T : V → ℝ,
        (IsLinearMap ℝ T ∧ ∀ u, |T u| ≤ M * N u) ↔
        ∃ p : Ultrafilter ℕ, ∀ u, T u = M * L p u := by
  obtain ⟨s, hd⟩ := selectSeq f
  choose L hL hbound using fun (p : Ultrafilter ℕ) (u : V) =>
    boundedLimit p (fun n => f (s n) (j u)) (N u) (fun n => hb u (s n))
  refine ⟨s, L, hL, fun M hM T => ?_⟩
  constructor
  · rintro ⟨hl, h⟩
    rcases hM.eq_or_lt with h0 | hpos
    · subst M
      refine ⟨pure 0, fun u => ?_⟩
      simpa using (show |T u| ≤ 0 by simpa using h u)
    let R := M⁻¹ • IsLinearMap.mk' T hl
    have ht (u : V) (b : ℝ) (hu : ∀ i, f i (j u) ≤ b) : R u ≤ b := by
      change M⁻¹ * T u ≤ b
      exact (inv_mul_le_iff₀ hpos).mpr
        ((le_abs_self _).trans ((h u).trans (mul_le_mul_of_nonneg_left (hs u b hu) hM)))
    obtain ⟨p, hp⟩ := unitLimit j f s hd hc R ht
    refine ⟨p, fun u => ?_⟩
    rw [tendsto_nhds_unique (hL p u) (hp u)]
    change T u = M * (M⁻¹ * T u)
    rw [mul_inv_cancel_left₀ hpos.ne']
  · rintro ⟨p, hp⟩
    have hlim (u : V) :
        Tendsto (fun n => M * f (s n) (j u)) (p : Filter ℕ) (𝓝 (T u)) := by
      rw [hp u]
      exact (hL p u).const_mul M
    constructor
    · constructor
      · intro u v
        apply tendsto_nhds_unique (hlim (u + v))
        simpa only [map_add, mul_add] using (hlim u).add (hlim v)
      · intro b u
        apply tendsto_nhds_unique (hlim (b • u))
        simp only [map_smul, smul_eq_mul, mul_left_comm M b]
        exact (hlim u).const_mul b
    · intro u
      rw [hp, abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (hbound p u) hM

end Representation

section Tests

variable {d : ℕ}

private instance : Nonempty (Test d) :=
  ⟨⟨0, contDiff_const, .zero, fun x => by simp⟩⟩

private instance : Nonempty (Density d) :=
  ⟨⟨0, aestronglyMeasurable_const, fun x => by simp⟩⟩

private theorem pairingBound (u : Input d) (g : E d → ℝ) (C : ℝ) (hg : ∀ x, ‖g x‖ ≤ C) :
    ‖∫ x, u x * g x‖ ≤ C * ‖u‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul C)
  exact ae_of_all _ fun x => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)

private def scalarAction (g : Density d) : Input d →ₗ[ℝ] ℝ :=
  integrateAgainst g.val g.property.1 ⟨1, g.property.2⟩

private def sample (a : ℝ) (z : Test d × Density d) : WeakDual ℝ (Input d) :=
  let A := (scalarAction z.2).mkContinuous 1 (fun u => pairingBound u _ _ z.2.property.2)
  let B := (testAction z.1).mkContinuous ‖boundedDiv z.1‖
    (fun u => pairingBound u _ _ (boundedDiv z.1).norm_coe_le_norm)
  StrongDual.toWeakDual (a • A + B)

private theorem sample_apply (a : ℝ) (z : Test d × Density d) (u : Input d) :
    sample a z u = a * scalarAction z.2 u + testAction z.1 u := rfl

private theorem sampleBound (a : ℝ) (ha : 0 ≤ a) (u : BV d) (z : Test d × Density d) :
    |sample a z u.val| ≤ a * ‖u.val‖ + variation u := by
  have h : |scalarAction z.2 u.val| ≤ ‖u.val‖ := by
    rw [← Real.norm_eq_abs]
    exact (pairingBound u.val _ _ z.2.property.2).trans_eq (one_mul _)
  have hbd : BddAbove (range fun F : Test d => |testAction F u.val|) := by
    obtain ⟨B, hB⟩ := u.property
    exact ⟨B, by rintro _ ⟨F, rfl⟩; exact hB F⟩
  rw [sample_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_ciSup hbd z.1))
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left h ha

/-! 取 L¹ 函数的符号可达到零阶项的上界。测试场允许反号，故散度配对
的上确界正好是分布全变差，包括奇异部分。 -/

private theorem signDensity (u : Input d) : ∃ g : Density d, scalarAction g u = ‖u‖ := by
  let g := fun x => if 0 ≤ u x then (1 : ℝ) else -1
  have hmeas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable u).measurable)
      measurable_const measurable_const
  have hb (x) : ‖g x‖ ≤ 1 := by unfold g; split <;> simp
  refine ⟨⟨g, hmeas.aestronglyMeasurable, hb⟩, ?_⟩
  change (∫ x, u x * g x) = ‖u‖
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp [g]
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

private theorem oppositeAction (F : Test d) (u : Input d) :
    ∃ G : Test d, testAction G u = -testAction F u := by
  let G : Test d := ⟨-F.val, F.property.1.neg, F.property.2.1.neg, fun x => by
    simpa using F.property.2.2 x⟩
  have he (x : E d) : divergence G x = -divergence F x := by
    simp [G, divergence, fderiv_neg, Finset.sum_neg_distrib]
  refine ⟨G, ?_⟩
  change (∫ x, u x * divergence G x) = -(∫ x, u x * divergence F x)
  simp only [he, mul_neg, integral_neg]

private theorem sampleSup (a : ℝ) (u : BV d) (b : ℝ)
    (h : ∀ z, sample a z u.val ≤ b) : a * ‖u.val‖ + variation u ≤ b := by
  obtain ⟨g, hg⟩ := signDensity u.val
  have hF (F : Test d) : testAction F u.val ≤ b - a * ‖u.val‖ := by
    have hx := h (F, g)
    rw [sample_apply, hg] at hx
    exact le_sub_iff_add_le'.mpr hx
  rw [← le_sub_iff_add_le']
  apply ciSup_le
  intro F
  obtain ⟨G, hG⟩ := oppositeAction F u.val
  have hn := hF G
  rw [hG] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hF F⟩

/-! 测试对的凸组合仍是测试对，配对也保持该凸组合。 -/

private theorem blendBound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v w : Y} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖b • v + c • w‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hc]
  simpa only [mul_one, hbc] using
    add_le_add (mul_le_mul_of_nonneg_left hv hb) (mul_le_mul_of_nonneg_left hw hc)

private theorem blendIntegral (u : Input d) (b c : ℝ) (v w r : E d → ℝ)
    (hv : Integrable (fun x => u x * v x)) (hw : Integrable (fun x => u x * w x))
    (hr : ∀ x, r x = b * v x + c * w x) :
    (∫ x, u x * r x) = b * (∫ x, u x * v x) + c * (∫ x, u x * w x) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hv.const_mul b) (hw.const_mul c)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [hr]
  ring

private theorem blendFields (F G : Test d) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1) :
    ∃ H : Test d, ∀ u : Input d,
      testAction H u = b * testAction F u + c * testAction G u := by
  have df : ContDiff ℝ 1 (b • F.val) := F.property.1.const_smul b
  have dg : ContDiff ℝ 1 (c • G.val) := G.property.1.const_smul c
  have hf : HasCompactSupport (b • F.val) :=
    F.property.2.1.comp_left (g := fun y => b • y) (smul_zero _)
  have hg : HasCompactSupport (c • G.val) :=
    G.property.2.1.comp_left (g := fun y => c • y) (smul_zero _)
  let H : Test d := ⟨b • F.val + c • G.val, df.add dg, hf.add hg, fun x =>
    blendBound hb hc hbc (F.property.2.2 x) (G.property.2.2 x)⟩
  refine ⟨H, fun u => ?_⟩
  have hi (K : Test d) : Integrable (fun x => u x * divergence K x) :=
    (L1.integrable_coeFn u).mul_bdd (boundedDiv K).continuous.aestronglyMeasurable
      (ae_of_all _ (boundedDiv K).norm_coe_le_norm)
  refine blendIntegral u b c _ _ (divergence H) (hi F) (hi G) ?_
  intro x
  unfold divergence
  change (∑ i : Fin d, (fderiv ℝ (b • F.val + c • G.val) x
    (EuclideanSpace.single i 1)) i) = _
  rw [fderiv_add (df.differentiable (by simp) x) (dg.differentiable (by simp) x),
    fderiv_const_smul (F.property.1.differentiable (by simp) x),
    fderiv_const_smul (G.property.1.differentiable (by simp) x)]
  simp only [add_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem blendDensities (g h : Density d) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1) :
    ∃ k : Density d, ∀ u : Input d,
      scalarAction k u = b * scalarAction g u + c * scalarAction h u := by
  let k : Density d := ⟨b • g.val + c • h.val,
    (g.property.1.const_smul b).add (h.property.1.const_smul c),
    fun x => blendBound hb hc hbc (g.property.2 x) (h.property.2 x)⟩
  refine ⟨k, fun u => ?_⟩
  have hi (w : Density d) : Integrable (fun x => u x * w.val x) :=
    (L1.integrable_coeFn u).mul_bdd w.property.1 (ae_of_all _ w.property.2)
  exact blendIntegral u b c g.val h.val k.val (hi g) (hi h) (fun x => rfl)

private theorem sampleConvex (a : ℝ) (z w : Test d × Density d)
    (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c = 1) :
    ∃ r, ∀ u, sample a r u = b * sample a z u + c * sample a w u := by
  obtain ⟨F, hF⟩ := blendFields z.1 w.1 hb hc hbc
  obtain ⟨g, hg⟩ := blendDensities z.2 w.2 hb hc hbc
  refine ⟨(F, g), fun u => ?_⟩
  simp only [sample_apply, hF, hg]
  ring

end Tests
end BVDual

open BVDual

theorem OMA.solution : type_of% @OMA.S_mo_391284_c2.main := by
  intro d _ a ha
  let : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (Input d) := Lp.SecondCountableTopology
  obtain ⟨s, L, hs⟩ := characterize (BV d).subtype (sample a)
    (fun u => a * ‖u.val‖ + variation u) (sampleConvex a) (sampleBound a ha) (sampleSup a)
  exact ⟨fun n => (s n).1, fun n => (s n).2, L, hs⟩

end
