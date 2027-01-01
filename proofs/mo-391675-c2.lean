import OMAStatements.S_mo_391675_c2

open MeasureTheory Set Metric
open scoped NNReal
namespace OMA.S_mo_391675_c2
variable {X B : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {J : B →ₗ[ℝ] (X → ℝ)}
  {g h : B → ℝ}

omit [T2Space X] [BorelSpace X] in
lemma Represents.add (hg : Represents J g) (hh : Represents J h) :
    Represents J (fun f => g f + h f) := by
  obtain ⟨μ, ν, i, j, m, n, a⟩ := hg
  obtain ⟨ρ, σ, k, l, p, q, b⟩ := hh
  refine ⟨μ + ρ, ν + σ, inferInstance, inferInstance, inferInstance, inferInstance, fun f => ?_⟩
  obtain ⟨u,v,e⟩ := a f
  obtain ⟨w,z,d⟩ := b f
  refine ⟨u.add_measure w, v.add_measure z, ?_⟩
  simp only [integral_add_measure u w, integral_add_measure v z, e, d]
  ring

omit [T2Space X] [BorelSpace X] in
lemma Represents.scale (hg : Represents J g) (c : ℝ) :
    Represents J (fun f => c * g f) := by
  obtain ⟨μ, ν, i, j, m, n, a⟩ := hg
  rcases le_total 0 c with hc | hc
  · let r : ℝ≥0 := ⟨c, hc⟩
    refine ⟨r • μ, r • ν, inferInstance, inferInstance, inferInstance, inferInstance, fun f => ?_⟩
    obtain ⟨u,v,e⟩ := a f
    refine ⟨u.smul_measure_nnreal, v.smul_measure_nnreal, ?_⟩
    simp only [integral_smul_nnreal_measure, integral_smul_nnreal_measure, e, mul_sub]
    rfl
  · let r : ℝ≥0 := ⟨-c, neg_nonneg.mpr hc⟩
    refine ⟨r • ν, r • μ, inferInstance, inferInstance, inferInstance, inferInstance, fun f => ?_⟩
    obtain ⟨u,v,e⟩ := a f
    refine ⟨v.smul_measure_nnreal, u.smul_measure_nnreal, ?_⟩
    simp only [integral_smul_nnreal_measure, integral_smul_nnreal_measure, e]
    change _ = -c * _ - -c * _
    ring

lemma atomic (rad : ∀ μ : Measure X, IsFiniteMeasure μ → μ.InnerRegular)
    (J : B →ₗ[ℝ] (X → ℝ)) (L : (X → ℝ) →L[ℝ] ℝ) :
    Represents J (fun f => L (J f)) := by
  have hl : L.toLinearMap ∈ Submodule.span ℝ (Set.range
      (fun x : X => LinearMap.proj x : X → (X → ℝ) →ₗ[ℝ] ℝ)) := by
    rw [LinearMap.mem_span_iff_continuous]
    have ht := induced_to_pi (fun f : X → ℝ => f)
    erw [induced_id] at ht
    erw [← ht]
    exact L.continuous
  change Represents J (fun f => L.toLinearMap (J f))
  generalize L.toLinearMap = l at hl ⊢
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x, rfl⟩ := hl
    refine ⟨Measure.dirac x, 0, inferInstance, inferInstance, rad _ inferInstance,
      rad _ inferInstance, fun f => ⟨integrable_dirac (by simp), by simp, ?_⟩⟩
    simp
  | zero =>
    exact ⟨0, 0, inferInstance, inferInstance, rad _ inferInstance, rad _ inferInstance,
      fun f => by simp⟩
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.scale c


lemma norming (rad : ∀ μ : Measure X, IsFiniteMeasure μ → μ.InnerRegular)
    (hc : ∀ f : B, J f ∈ closure (J '' closedBall 0 1) → ‖f‖ ≤ 1)
    (x : B) (r : ℝ) (hr : r < ‖x‖) :
    ∃ g : WeakDual ℝ B, Represents J g ∧ g ∈ dualBall B ∧ r < g x := by
  by_cases hn : r < 0
  · exact ⟨0, ⟨0, 0, inferInstance, inferInstance, rad _ inferInstance, rad _ inferInstance,
      fun f => by simp; rfl⟩, by simp [dualBall], hn⟩
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  have sp : 0 < s := lt_of_le_of_lt (not_lt.mp hn) hrs
  have hout : J (s⁻¹ • x) ∉ closure (J '' closedBall 0 1) := by
    intro h
    have t := hc _ h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr sp).le, inv_mul_le_iff₀ sp, mul_one] at t
    exact hs.not_ge t
  obtain ⟨L, u, hL, hx⟩ := geometric_hahn_banach_closed_point
    ((convex_closedBall (0 : B) 1).linear_image J).closure isClosed_closure hout
  have hb (y : B) (hy : ‖y‖ ≤ 1) : L (J y) < u :=
    hL _ (subset_closure ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩)
  have up : 0 < u := by simpa using hb 0 (by simp)
  let A := u⁻¹ • (L.toLinearMap.comp J)
  have ha (y : B) (hy : ‖y‖ ≤ 1) : A y ≤ 1 := by
    change u⁻¹ * L (J y) ≤ 1
    rw [inv_mul_le_iff₀ up, mul_one]
    exact (hb y hy).le
  have bound (y : B) : ‖A y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul]
    by_cases hy : y = 0
    · simp [hy]
    have h : ‖(‖y‖⁻¹ : ℝ) • y‖ ≤ 1 := (norm_smul_inv_norm hy).le
    have a := ha _ h
    have b := ha (-((‖y‖⁻¹ : ℝ) • y)) (by rwa [norm_neg])
    rw [map_neg] at b
    have t := abs_le.mpr (show -1 ≤ A (‖y‖⁻¹ • y) ∧ A (‖y‖⁻¹ • y) ≤ 1 from
      ⟨by linarith, a⟩)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hy), mul_one] at t
    exact t
  let G := A.mkContinuous 1 bound
  refine ⟨WeakDual.toStrongDual.symm G, (atomic rad J L).scale u⁻¹, ?_, ?_⟩
  · show WeakDual.toStrongDual (WeakDual.toStrongDual.symm G) ∈ closedBall 0 1
    rw [LinearEquiv.apply_symm_apply, mem_closedBall_zero_iff]
    exact G.opNorm_le_bound zero_le_one bound
  · change r < u⁻¹ * L (J x)
    rw [map_smul, map_smul, smul_eq_mul, lt_inv_mul_iff₀ sp] at hx
    rw [lt_inv_mul_iff₀ up]
    nlinarith

end OMA.S_mo_391675_c2

open OMA.S_mo_391675_c2

theorem OMA.solution : type_of% @OMA.S_mo_391675_c2.main := by
  intro X _ _ _ _ rad B _ _ _ J _ hc
  let M := {g : WeakDual ℝ B | Represents J g}
  have upper (g : WeakDual ℝ B) (hg : g ∈ dualBall B) (f : B) : g f ≤ ‖f‖ := by
    have h : ‖WeakDual.toStrongDual g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    calc
      g f ≤ ‖(WeakDual.toStrongDual g) f‖ := Real.le_norm_self _
      _ ≤ ‖WeakDual.toStrongDual g‖ * ‖f‖ := (WeakDual.toStrongDual g).le_opNorm f
      _ ≤ 1 * ‖f‖ := by gcongr
      _ = ‖f‖ := one_mul _
  have lub (f : B) : IsLUB ((fun g : WeakDual ℝ B => g f) '' (M ∩ dualBall B)) ‖f‖ := by
    constructor
    · rintro _ ⟨g, hg, rfl⟩
      exact upper g hg.2 f
    · intro r hr
      by_contra! h
      obtain ⟨g, hm, hb, hgt⟩ := norming rad hc f r h
      exact hgt.not_ge (hr ⟨g, ⟨hm, hb⟩, rfl⟩)
  have eq : closure (M ∩ dualBall B) = dualBall B := by
    have hclosed : IsClosed (dualBall B) := WeakDual.isClosed_closedBall 0 1
    apply Set.Subset.antisymm (closure_minimal Set.inter_subset_right hclosed)
    intro g hg
    by_contra hn
    have hm : Convex ℝ M := by
      intro a ha b hb p q _ _ _
      exact ((show Represents J a from ha).scale p).add
        ((show Represents J b from hb).scale q)
    have hd : Convex ℝ (dualBall B) :=
      (convex_closedBall (0 : StrongDual ℝ B) 1).linear_preimage
        (WeakDual.toStrongDual (𝕜 := ℝ) (E := B)).toLinearMap
    have : LocallyConvexSpace ℝ (WeakDual ℝ B) := WeakBilin.locallyConvexSpace
    obtain ⟨L, u, ha, hb⟩ := geometric_hahn_banach_closed_point
      (hm.inter hd).closure isClosed_closure hn
    obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ B) L
    rw [← hf] at ha hb
    have hu : ‖f‖ ≤ u := by
      apply (lub f).2
      rintro _ ⟨a, h, rfl⟩
      exact (ha a (subset_closure h)).le
    exact (show u < g f from hb).not_ge ((upper g hg f).trans hu)
  refine ⟨?_, eq, lub⟩
  intro g
  let c := ‖WeakDual.toStrongDual g‖ + 1
  have hp : 0 < c := by unfold c; positivity
  have h : c⁻¹ • g ∈ closure (M ∩ dualBall B) := by
    rw [eq]
    apply mem_closedBall_zero_iff.mpr
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_le_iff₀ hp, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hm : MapsTo (fun a : WeakDual ℝ B => c • a) (M ∩ dualBall B) M :=
    fun a ha => (show Represents J a from ha.1).scale c
  have cont : Continuous (fun a : WeakDual ℝ B => c • a) := continuous_id.const_smul c
  have t := map_mem_closure cont h hm
  simpa only [smul_inv_smul₀ hp.ne'] using t
