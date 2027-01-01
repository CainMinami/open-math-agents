import OMAStatements.S_mo_414824_c2

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open OMA.S_mo_414824_c2

namespace Factorization414824

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y]
  {μ : Measure X} {s : ℝ} {f : X → Y}

private lemma gradient (h : HolderExhaustion μ s f) :
    ∃ g : X → ℝ, Integrable g μ ∧ (∀ x, 0 ≤ g x) ∧
      ∃ N : Set X, μ N = 0 ∧ ∀ x ∉ N, ∀ y ∉ N,
        dist (f x) (f y) ≤ (g x + g y) * dist x y ^ s := by
  obtain ⟨E, hm, he, hi, hd⟩ := h
  let N := (⋃ t, E t)ᶜ
  have hn : μ N = 0 := by
    by_contra hne
    have hh : (∫⁻ _ in Set.Ioi (0 : ℝ), μ N) < ∞ :=
      lt_of_le_of_lt (lintegral_mono fun t =>
        measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion E t))) hi
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hne] at hh
    exact lt_irrefl _ hh
  let S (x : X) := {t : ℝ | 0 < t ∧ x ∈ E t}
  let g (x : X) := sInf (S x)
  have gn (x) : 0 ≤ g x := Real.sInf_nonneg fun _ ht => ht.1.le
  have sne (x) (hx : x ∉ N) : (S x).Nonempty := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (not_not.mp hx : x ∈ ⋃ t, E t)
    exact ⟨max 1 t, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hm (le_max_right _ _) ht⟩
  have gl (x) {t : ℝ} (ht : 0 < t) (hx : x ∈ E t) : g x ≤ t :=
    csInf_le ⟨0, fun _ ha => ha.1.le⟩ (show t ∈ S x from ⟨ht, hx⟩)
  have level (x) (hx : x ∉ N) {t : ℝ} (ht : g x < t) : x ∈ E t := by
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (sne x hx) ht
    exact hm hut.le hu.2
  have gm : Measurable g := by
    apply measurable_of_Iio
    intro t
    by_cases ht : 0 < t
    · have eq : g ⁻¹' Set.Iio t = N ∪ ⋃ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < t}, E q.val := by
        ext x
        change g x < t ↔ _
        constructor
        · intro hx
          by_cases hn' : x ∈ N
          · exact Or.inl hn'
          obtain ⟨q, hq, hqt⟩ := exists_rat_btwn hx
          exact Or.inr (Set.mem_iUnion.mpr ⟨⟨q, (gn x).trans_lt hq, hqt⟩, level x hn' hq⟩)
        · rintro (hx | hx)
          · have hs : S x = ∅ := Set.eq_empty_of_forall_notMem fun a ha =>
              hx (Set.mem_iUnion.mpr ⟨a, ha.2⟩)
            simpa [g, hs, Real.sInf_empty] using ht
          obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
          exact (gl x q.property.1 hq).trans_lt q.property.2
      rw [eq]
      exact (MeasurableSet.iUnion_of_monotone hm he).compl.union
        (MeasurableSet.iUnion fun _ => he _)
    · have eq : g ⁻¹' Set.Iio t = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx => ht ((gn x).trans_lt hx)
      rw [eq]
      exact MeasurableSet.empty
  have gi : Integrable g μ := by
    refine ⟨gm.aestronglyMeasurable, ?_⟩
    have h0 : 0 ≤ᵐ[μ] g := Eventually.of_forall gn
    rw [hasFiniteIntegral_iff_ofReal h0, lintegral_eq_lintegral_meas_lt μ h0 gm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact measure_mono fun x hx hx' => (not_lt_of_ge (gl x ht hx')) hx
  refine ⟨g, gi, gn, N, hn, ?_⟩
  intro x hx y hy
  have lim : Tendsto (fun t : ℝ => t * dist x y ^ s) (𝓝[>] (g x + g y))
      (𝓝 ((g x + g y) * dist x y ^ s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change g x + g y < t at ht
  exact hd t ((add_nonneg (gn x) (gn y)).trans_lt ht)
    x (level x hx ((le_add_of_nonneg_right (gn y)).trans_lt ht))
    y (level y hy ((le_add_of_nonneg_left (gn x)).trans_lt ht))

private lemma necessary {k : ℕ} {L : ℝ≥0} (h : Factors μ s f k L) :
    HolderExhaustion μ s f := by
  obtain ⟨u, v, _, hu, hv, hf⟩ := h
  choose g gi gn N hn hd using fun i => (hu i).2
  let G (x : X) := ∑ i, g i x
  have Gi : Integrable G μ := integrable_finsetSum _ fun i _ => gi i
  have Gn (x) : 0 ≤ G x := Finset.sum_nonneg fun i _ => gn i x
  have sub (i) (x) : g i x ≤ G x :=
    Finset.single_le_sum (f := fun j => g j x) (fun j _ => gn j x) (Finset.mem_univ i)
  let w (x : X) := 2 * (L : ℝ) * G x
  have wi : Integrable w μ := Gi.const_mul _
  let b := wi.aemeasurable.mk w
  have bm : Measurable b := wi.aemeasurable.measurable_mk
  have bw : w =ᵐ[μ] b := wi.aemeasurable.ae_eq_mk
  let D := (⋃ i, N i) ∪ {x | ¬ w x = b x}
  have dz : μ D = 0 := measure_union_null (measure_iUnion_null hn) (ae_iff.mp bw)
  let M := toMeasurable μ D
  have mz : μ M = 0 := (measure_toMeasurable D).trans dz
  let E (t : ℝ) := {x | b x ≤ t} \ M
  refine ⟨E, fun _ _ h _ hx => ⟨le_trans hx.1 h, hx.2⟩,
    fun t => (measurableSet_le bm measurable_const).diff (measurableSet_toMeasurable μ D), ?_, ?_⟩
  · have be : 0 ≤ᵐ[μ] b := by
      filter_upwards [bw] with x hx
      change 0 ≤ b x
      rw [← hx]
      exact mul_nonneg (by positivity) (Gn x)
    have bi : Integrable b μ := wi.congr bw
    have ht := (hasFiniteIntegral_iff_ofReal be).mp bi.hasFiniteIntegral
    rw [lintegral_eq_lintegral_meas_lt μ be bm.aemeasurable] at ht
    refine lt_of_le_of_lt (lintegral_mono fun t => le_of_eq (measure_congr ?_)) ht
    have out : ∀ᵐ x ∂μ, x ∉ M := by simpa [ae_iff] using mz
    filter_upwards [out] with x hx
    apply propext
    change (¬ (b x ≤ t ∧ x ∉ M)) ↔ t < b x
    simp [hx]
  intro t _ x hx y hy
  have clean (a) (ha : a ∈ E t) : w a ≤ t ∧ ∀ i, a ∉ N i := by
    have ha' : a ∉ D := fun h => ha.2 (subset_toMeasurable μ D h)
    have eq : w a = b a := not_not.mp fun h => ha' (Or.inr h)
    exact ⟨eq.trans_le ha.1, fun i hi => ha' (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩))⟩
  obtain ⟨wx, nx⟩ := clean x hx
  obtain ⟨wy, ny⟩ := clean y hy
  have hp : 0 ≤ dist x y ^ s := by positivity
  have du : dist (u x) (u y) ≤ (G x + G y) * dist x y ^ s := by
    apply (dist_pi_le_iff (mul_nonneg (add_nonneg (Gn x) (Gn y)) hp)).mpr
    intro i
    exact (hd i x (nx i) y (ny i)).trans
      (mul_le_mul_of_nonneg_right (add_le_add (sub i x) (sub i y)) hp)
  have bound : (L : ℝ) * (G x + G y) ≤ t := by
    dsimp [w] at wx wy
    linarith
  rw [← hf x, ← hf y]
  refine (hv.dist_le_mul _ _).trans ?_
  change (L : ℝ) * dist (u x) (u y) ≤ _
  refine (mul_le_mul_of_nonneg_left du L.coe_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound hp

end Factorization414824

open Factorization414824

theorem OMA.solution : type_of% @OMA.S_mo_414824_c2.main := by
  intro X Y _ _ _ _ _ _ μ s f _ hf
  constructor
  · rintro ⟨k, L, h⟩
    exact necessary h
  intro y₀ hi k A B e he hb h
  obtain ⟨g, gi, gn, N, hn, hd⟩ := gradient h
  let u (x : X) := e (f x) - e y₀
  have um : Measurable u := (he.continuous.measurable.comp hf).sub measurable_const
  have du (x y) : dist (u x) (u y) = dist (e (f x)) (e (f y)) :=
    dist_sub_right _ _ _
  have lower (x y) : dist (f x) (f y) ≤ (B : ℝ) * dist (u x) (u y) := by
    rw [du]
    exact hb.le_mul_dist _ _
  choose r hr using fun z : Set.range u => z.property
  let v (z : Set.range u) := f (r z)
  refine ⟨u, v, um, ?_, lipschitzWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro i
    refine ⟨?_, fun x => (A : ℝ) * g x, gi.const_mul _,
      fun x => mul_nonneg A.coe_nonneg (gn x), N, hn, ?_⟩
    · apply (hi.const_mul (A : ℝ)).mono'
        ((measurable_pi_apply i).comp um).aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      change ‖e (f x) i - e y₀ i‖ ≤ (A : ℝ) * dist (f x) y₀
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist _ _ i).trans (he.dist_le_mul _ _)
    intro x hx y hy
    refine (dist_le_pi_dist (u x) (u y) i).trans ?_
    rw [du, ← mul_add, mul_assoc]
    exact (he.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd x hx y hy) A.coe_nonneg)
  · intro z w
    have l := lower (r z) (r w)
    rw [hr z, hr w] at l
    exact l
  intro x
  have l := lower (r (Set.rangeFactorization u x)) x
  rw [hr] at l
  change dist (v (Set.rangeFactorization u x)) (f x) ≤ (B : ℝ) * dist (u x) (u x) at l
  rw [dist_self, mul_zero] at l
  exact dist_le_zero.mp l
