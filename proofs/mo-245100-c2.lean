import OMAStatements.S_mo_245100_c2

open Topology Filter Set
namespace OMA.S_mo_245100_c2
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {F : Submodule ℝ (E →ₗ[ℝ] ℝ)} {U : Set E}

private lemma disk (F : Submodule ℝ (E →ₗ[ℝ] ℝ)) (U : Set E) :
    (dualPolar F U).Nonempty ∧ AbsConvex ℝ (dualPolar F U) := by
  refine ⟨⟨0, ⟨0, F.zero_mem, rfl⟩, by simp⟩, balanced_iff_smul_mem.mpr ?_, ?_⟩
  · rintro a ha _ ⟨⟨f, hf, rfl⟩, h⟩
    refine ⟨⟨a • f, F.smul_mem a hf, rfl⟩, fun x hx => ?_⟩
    change |a * f x| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (by simpa using ha) (abs_nonneg _) (h x hx)
  · rintro _ ⟨⟨f, hf, rfl⟩, h⟩ _ ⟨⟨g, hg, rfl⟩, k⟩ a b ha hb hab
    refine ⟨⟨a • f + b • g, F.add_mem (F.smul_mem a hf) (F.smul_mem b hg), rfl⟩,
      fun x hx => ?_⟩
    change |a * f x + b * g x| ≤ 1
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left (h x hx) ha)
      (mul_le_mul_of_nonneg_left (k x hx) hb)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

private lemma bounded_cont (hU : U ∈ 𝓝 (0 : E)) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ U, |f x| ≤ 1) : Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  have hc : Tendsto (fun x : E => (2 / ε) • x) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun x : E => (2 / ε) • x) := by fun_prop
    simpa only [smul_zero] using c.tendsto 0
  filter_upwards [hc hU] with x hx
  have hb := h _ hx
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (show 0 < 2 / ε by positivity),
    div_mul_eq_mul_div, div_le_iff₀ hε] at hb
  rw [Real.dist_eq, sub_zero]
  linarith

private lemma alaoglu (hc : ∀ f : E →ₗ[ℝ] ℝ, Continuous f ↔ f ∈ F)
    (hU : U ∈ 𝓝 (0 : E)) : IsCompact (dualPolar F U) := by
  have bounds (x : E) : ∃ r : ℝ, 0 < r ∧ r • x ∈ U := by
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝 0) (𝓝 0) := by
      have c : Continuous (fun r : ℝ => r • x) := by fun_prop
      simpa only [zero_smul] using c.tendsto 0
    obtain ⟨δ, hd, hs⟩ := Metric.mem_nhds_iff.mp (ht hU)
    exact ⟨δ / 2, by positivity, hs (by simp [Metric.mem_ball, abs_of_pos hd, hd])⟩
  choose r hr hu using bounds
  apply (isCompact_univ_pi (s := fun x => Icc (-(1 / r x)) (1 / r x))
    (fun _ => isCompact_Icc)).of_isClosed_subset
  · have he : dualPolar F U = range ((↑) : (E →ₗ[ℝ] ℝ) → E → ℝ) ∩
        ⋂ x ∈ U, {f : E → ℝ | |f x| ≤ 1} := by
      ext f
      simp only [dualPolar, mem_ofPred_eq, mem_inter_iff, mem_range, mem_iInter]
      constructor
      · rintro ⟨⟨g, _, rfl⟩, h⟩
        exact ⟨⟨g, rfl⟩, h⟩
      · rintro ⟨⟨g, rfl⟩, h⟩
        exact ⟨⟨g, (hc g).mp (bounded_cont hU g h), rfl⟩, h⟩
    rw [he]
    exact (LinearMap.isClosed_range_coe E ℝ (RingHom.id ℝ)).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply x).abs continuous_const)
  · rintro _ ⟨⟨g, _, rfl⟩, h⟩ x _
    have hx := h _ (hu x)
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (hr x), mul_comm] at hx
    exact abs_le.mp ((le_div_iff₀ (hr x)).mpr hx)

variable [LocallyConvexSpace ℝ E]

private lemma separate (hz : (0 : E) ∈ U) (hs : ∀ y ∈ U, -y ∈ U)
    (hv : Convex ℝ U) (hc : IsClosed U) {x : E} (hx : x ∉ U) :
    ∃ f : StrongDual ℝ E, (∀ y ∈ U, |f y| ≤ 1) ∧ 1 < f x := by
  obtain ⟨g, t, hg, hgt⟩ := geometric_hahn_banach_closed_point hv hc hx
  have ht : 0 < t := by simpa using hg 0 hz
  refine ⟨t⁻¹ • g, fun y hy => ?_, ?_⟩
  · change |t⁻¹ * g y| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_one]
    have hn := hg _ (hs y hy)
    rw [map_neg] at hn
    exact abs_le.mpr ⟨by linarith, (hg _ hy).le⟩
  · change 1 < t⁻¹ * g x
    rwa [lt_inv_mul_iff₀ ht, mul_one]

private lemma recovery (hc : ∀ f : E →ₗ[ℝ] ℝ, Continuous f ↔ f ∈ F)
    (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), polar (dualPolar F V) ⊆ U := by
  obtain ⟨V, ⟨hn, hcl, ha⟩, hs⟩ := (nhds_hasBasis_absConvex_closed ℝ E).mem_iff.mp hU
  refine ⟨V, hn, fun x hx => hs ?_⟩
  change x ∈ V
  by_contra h
  obtain ⟨g, hg, hgt⟩ := separate (mem_of_mem_nhds hn)
    (fun _ hy => ha.1.neg_mem_iff.mpr hy) ha.2 hcl h
  exact (not_le.mpr hgt) ((le_abs_self _).trans
    (hx g ⟨⟨g.toLinearMap, (hc _).mp g.continuous, rfl⟩, hg⟩))

/- A functional outside a compact disk can already be separated on finitely
many coordinates. On linear functions this separator is evaluation at one vector. -/
omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
private lemma compact_bipolar {K : Set (E → ℝ)} (hn : K.Nonempty)
    (ha : AbsConvex ℝ K) (hk : IsCompact K) (hl : ∀ f ∈ K, ∃ g ∈ F, ⇑g = f)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ x ∈ polar K, |f x| ≤ 1) : ⇑f ∈ K := by
  classical
  by_contra h
  have ho := hk.isClosed.isOpen_compl.mem_nhds h
  rw [nhds_pi, Filter.mem_pi'] at ho
  obtain ⟨I, t, ht, hs⟩ := ho
  let P : (E → ℝ) →ₗ[ℝ] (↥I → ℝ) := LinearMap.pi fun i => LinearMap.proj i.val
  have hp : P f ∉ P '' K := by
    rintro ⟨g, hg, he⟩
    apply hs _ hg
    intro i hi
    have eq : g i = f i := congrFun he ⟨i, hi⟩
    rw [eq]
    exact mem_of_mem_nhds (ht i)
  have hz : 0 ∈ P '' K := ⟨0, ha.1.zero_mem hn, map_zero P⟩
  have hm : ∀ y ∈ P '' K, -y ∈ P '' K := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, ha.1.neg_mem_iff.mpr hy, map_neg P y⟩
  have hpc : Continuous P := continuous_pi fun i => continuous_apply i.val
  obtain ⟨L, hL, hLf⟩ := separate hz hm (ha.2.linear_image P) (hk.image hpc).isClosed hp
  let e : ↥I → ↥I → ℝ := fun i => Pi.single i 1
  let x : E := ∑ i : ↥I, L (e i) • i.val
  have eval (g : E →ₗ[ℝ] ℝ) : L (P g) = g x := by
    have he : P g = ∑ i : ↥I, g i.val • e i := by
      ext j
      change g j.val = _
      simp [Finset.sum_apply, e, Pi.single_apply]
    rw [he, map_sum]
    unfold x
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hx : x ∈ polar K := by
    intro g hg
    obtain ⟨l, _, rfl⟩ := hl g hg
    rw [← eval]
    exact hL _ (mem_image_of_mem P hg)
  rw [eval] at hLf
  exact (not_le.mpr hLf) ((le_abs_self _).trans (hf x hx))

end OMA.S_mo_245100_c2

open OMA.S_mo_245100_c2

theorem OMA.solution : type_of% @OMA.S_mo_245100_c2.main := by
  intro E _ _ _ _ _ _ F _hsep
  refine ⟨⟨fun hc => ⟨fun f hf => (hc f).mpr hf, ?_⟩, ?_⟩, ?_⟩
  · intro U hu
    obtain ⟨V, hv, hs⟩ := recovery hc hu
    exact ⟨dualPolar F V, (disk F V).1, (disk F V).2, alaoglu hc hv,
      fun _ h => h.1, hs⟩
  · rintro ⟨hc, hm⟩ f
    refine ⟨fun hf => ?_, hc f⟩
    have hu : {x | |f x| ≤ 1} ∈ 𝓝 (0 : E) :=
      mem_of_superset ((isOpen_lt hf.abs (continuous_const (y := (1 : ℝ)))).mem_nhds
        (by simp)) (fun x h => (show |f x| < 1 from h).le)
    obtain ⟨K, hn, ha, hk, hl, hs⟩ := hm _ hu
    obtain ⟨g, hg, he⟩ := hl _ (compact_bipolar hn ha hk hl f (fun _ h => hs h))
    have : g = f := LinearMap.ext (congrFun he)
    exact this ▸ hg
  · intro hc
    refine ⟨fun _ h => alaoglu hc h, ⟨fun U => ⟨recovery hc, ?_⟩⟩⟩
    rintro ⟨V, hv, hs⟩
    exact mem_of_superset hv (fun x hx => hs (fun _ hf => hf.2 x hx))
