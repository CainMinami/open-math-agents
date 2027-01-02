import OMAStatements.S_mo_145182_c2

open Filter Topology Function

namespace SeriesCriterion

variable {R I : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

private theorem separated [Infinite I]
    (h : ∀ x : I → R, (∀ a : I → R, Summable (fun i => a i * x i)) →
      (support x).Finite) : T2Space R := by
  have : T0Space R := by
    apply (t0Space_iff_inseparable R).2
    intro x y hxy
    by_contra ne
    have hf := h (fun _ => x - y) (by
      intro a
      refine ⟨0, ?_⟩
      change Tendsto (fun s : Finset I => ∑ i ∈ s, a i * (x - y)) atTop (𝓝 0)
      apply tendsto_def.2
      intro U hU
      apply Eventually.of_forall
      intro s
      have hs := hxy.specializes.map (f := fun z => ∑ i ∈ s, a i * (z - y))
        (by fun_prop)
      simp only [sub_self, mul_zero, Finset.sum_const_zero] at hs
      exact hs.pure_le_nhds hU)
    exact Set.infinite_univ (α := I) (by simpa [support, sub_ne_zero.mpr ne] using hf)
  infer_instance

omit [IsTopologicalRing R] in
private theorem restrictSeries {x : I → R} (hx : ∀ a : I → R, Summable (fun i => a i * x i))
    (e : ℕ ↪ I) (b : ℕ → R) : Summable (fun n => b n * x (e n)) := by
  have h := hx (extend e b 0)
  have hc := (e.injective.summable_iff (f := fun i => extend e b 0 i * x i)
    (by intro i hi; rw [extend_apply' _ _ _ hi]; simp)).2 h
  simpa only [comp_def, e.injective.extend_apply] using hc

omit [IsTopologicalRing R] in
private theorem expansion (a : ℕ → R) :
    HasSum (fun n => a n • (Pi.single n 1 : ℕ → R)) a := by
  apply Pi.hasSum.mpr
  intro j
  convert hasSum_single (f := fun n => (a n • (Pi.single n 1 : ℕ → R)) j)
    j (by intro n hn; simp [Ne.symm hn]) using 1
  simp

omit [IsTopologicalRing R] in
private theorem finiteColumns [Infinite I]
    (h : ∀ x : I → R, (∀ a : I → R, Summable (fun i => a i * x i)) →
      (support x).Finite) (L : (ℕ → R) →L[R] R) :
    (support (fun n => L (Pi.single n 1))).Finite := by
  let e := Infinite.natEmbedding I
  let x : ℕ → R := fun n => L (Pi.single n 1)
  have hf := h (extend e x 0) (by
    intro a
    apply (e.injective.summable_iff (by
      intro i hi
      rw [extend_apply' _ _ _ hi]
      simp)).1
    have hs := expansion (a ∘ e)
    simpa only [comp_def, e.injective.extend_apply, x, map_smul, smul_eq_mul] using
      (L.hasSum hs).summable)
  exact (hf.preimage e.injective.injOn).subset (by
    intro n hn
    change extend e x 0 (e n) ≠ 0
    rw [e.injective.extend_apply]
    exact hn)

/-- A failure of uniform control gives disjoint bad blocks. Their coefficients
can be pasted into a single family, contradicting the Cauchy condition. -/
private theorem uniformTail {x : ℕ → R}
    (hx : ∀ a : ℕ → R, Summable (fun i => a i * x i)) {U : Set R} (hU : U ∈ 𝓝 0) :
    ∃ s : Finset ℕ, ∀ t : Finset ℕ, Disjoint t s →
      ∀ a : ℕ → R, (∑ i ∈ t, a i * x i) ∈ U := by
  classical
  by_contra! bad
  obtain ⟨t, ht, hd⟩ := exists_seq_of_forall_finset_exists'
    (fun t : Finset ℕ => ∃ a : ℕ → R, (∑ i ∈ t, a i * x i) ∉ U) Disjoint (by
      intro S _
      obtain ⟨t, dt, a, ha⟩ := bad (S.biUnion id)
      exact ⟨t, ⟨a, ha⟩, fun s hs => dt.symm.mono_left
        (fun i hi => Finset.mem_biUnion.mpr ⟨s, hs, hi⟩)⟩)
  choose a ha using ht
  let b : ℕ → R := fun i => if h : ∃ n, i ∈ t n then a h.choose i else 0
  obtain ⟨s, hs⟩ := (hx b).vanishing hU
  have ev : ∀ᶠ n in atTop, ∀ i ∈ s, i ∉ t n := by
    apply (eventually_all_finset s).2
    intro i _
    by_cases h : ∃ m, i ∈ t m
    · obtain ⟨m, hm⟩ := h
      filter_upwards [eventually_gt_atTop m] with n hn
      exact Finset.disjoint_left.mp (hd hn.ne) hm
    · exact Eventually.of_forall (not_exists.mp h)
  obtain ⟨n, hn⟩ := ev.exists
  apply ha n
  have eq : ∑ i ∈ t n, a n i * x i = ∑ i ∈ t n, b i * x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : ∃ m, i ∈ t m := ⟨n, hi⟩
    have he : h.choose = n := by
      by_contra ne
      exact Finset.disjoint_left.mp (hd ne) h.choose_spec hi
    simp only [b, dif_pos h, he]
  rw [eq]
  exact hs _ (Finset.disjoint_left.mpr (fun i hi => hn i hi)).symm

private theorem realize [T2Space R] {x : ℕ → R}
    (hx : ∀ a : ℕ → R, Summable (fun i => a i * x i)) :
    ∃ L : (ℕ → R) →L[R] R, ∀ n, L (Pi.single n 1) = x n := by
  let F : (ℕ → R) →ₗ[R] R := {
    toFun := fun a => ∑' i, a i * x i
    map_add' := by
      intro a b
      simpa only [Pi.add_apply, add_mul] using (hx a).tsum_add (hx b)
    map_smul' := by
      intro c a
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply] using
        (hx a).tsum_mul_left c }
  have hc : Continuous F := by
    apply continuous_of_continuousAt_zero F
    rw [ContinuousAt, map_zero]
    apply tendsto_def.2
    intro U hU
    obtain ⟨V, hv, hclosed, sub⟩ := exists_mem_nhds_isClosed_subset hU
    have hadd : (fun p : R × R => p.1 + p.2) ⁻¹' V ∈ 𝓝 ((0 : R), (0 : R)) :=
      (continuous_fst.add continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hv)
    rw [nhds_prod_eq] at hadd
    obtain ⟨A, ha, B, hb, hab⟩ := mem_prod_iff.mp hadd
    obtain ⟨s, hs⟩ := uniformTail hx ha
    have head : Continuous (fun a : ℕ → R => ∑ i ∈ s, a i * x i) := by fun_prop
    have ev : ∀ᶠ a : ℕ → R in 𝓝 0, (∑ i ∈ s, a i * x i) ∈ B :=
      head.continuousAt.eventually (by simpa using hb)
    filter_upwards [ev] with a ha'
    apply sub
    apply hclosed.mem_of_tendsto (hx a).hasSum
    filter_upwards [eventually_ge_atTop s] with t ht
    change (∑ i ∈ t, a i * x i) ∈ V
    rw [← Finset.sum_sdiff ht]
    exact hab (show (_, _) ∈ A ×ˢ B from ⟨hs (t \ s) Finset.disjoint_sdiff.symm a, ha'⟩)
  refine ⟨⟨F, hc⟩, fun n => ?_⟩
  change ∑' i, (Pi.single n 1 : ℕ → R) i * x i = x n
  rw [tsum_eq_single n (by intro i hi; simp [hi])]
  simp

end SeriesCriterion

open SeriesCriterion

theorem OMA.solution : type_of% @OMA.S_mo_145182_c2.main := by
  classical
  intro R I _ _ _ _
  constructor
  · intro h
    have ht := separated h
    refine ⟨ht, fun L => ?_⟩
    have hf := finiteColumns h L
    refine ⟨hf.toFinset, fun a b hab => ?_⟩
    have eq : (fun n => L (a n • (Pi.single n 1 : ℕ → R))) =
        (fun n => L (b n • (Pi.single n 1 : ℕ → R))) := by
      funext n
      by_cases hn : n ∈ hf.toFinset
      · rw [hab n hn]
      · have hz : L (Pi.single n 1) = 0 := by
          simpa only [Set.Finite.mem_toFinset, mem_support, not_not] using hn
        simp only [map_smul, hz, smul_zero]
    have ha := L.hasSum (expansion a)
    rw [eq] at ha
    exact ha.unique (L.hasSum (expansion b))
  · rintro ⟨ht, h⟩ x hx
    by_contra hinf
    let u := Set.Infinite.natEmbedding (support x) hinf
    let e : ℕ ↪ I := u.trans (Function.Embedding.subtype _)
    obtain ⟨L, hL⟩ := realize (x := x ∘ e) (restrictSeries hx e)
    obtain ⟨s, hs⟩ := h L
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
    have he := hs (Pi.single n 1) 0 (by
      intro i hi
      have ne : i ≠ n := fun eq => hn (eq ▸ hi)
      simp [ne])
    rw [hL, map_zero] at he
    exact (u n).property he

