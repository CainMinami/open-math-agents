import OMAStatements.S_mo_462388_c2

open TopologicalSpace in
private lemma aux_mem_iff (p : ℕ) {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    (f : M → ZMod p) :
    f ∈ OMA.S_mo_462388_c2.dualGroup p M ↔ ∃ g : Module.Dual (ZMod p) M, (g : M → ZMod p) = f := by
  unfold OMA.S_mo_462388_c2.dualGroup
  simp [LinearMap.mem_range]

private lemma aux_closed (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (ZMod p) M] :
    IsClosed (OMA.S_mo_462388_c2.dualGroup p M : Set (M → ZMod p)) := by
  have h : (OMA.S_mo_462388_c2.dualGroup p M : Set (M → ZMod p)) =
      Set.range ((↑) : (M →ₗ[ZMod p] ZMod p) → M → ZMod p) := by
    ext f
    simp only [SetLike.mem_coe, aux_mem_iff, Set.mem_range]
  rw [h]
  exact LinearMap.isClosed_range_coe _ _ _

private lemma aux_compact (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (ZMod p) M] :
    CompactSpace (OMA.S_mo_462388_c2.dualGroup p M) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact isCompact_iff_compactSpace.mp (aux_closed p M).isCompact

/-- Every linear functional on the dual agrees with an evaluation on a finite set. -/
private lemma aux_eval (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module (ZMod p) M]
    (I : Finset (Module.Dual (ZMod p) M)) (g : Module.Dual (ZMod p) (Module.Dual (ZMod p) M)) :
    ∃ v : M, ∀ w ∈ I, w v = g w := by
  classical
  let T : M →ₗ[ZMod p] (I → ZMod p) :=
    { toFun := fun v w => (w : Module.Dual (ZMod p) M) v
      map_add' := fun a b => by ext w; simp
      map_smul' := fun c a => by ext w; simp }
  let y : I → ZMod p := fun w => g w
  by_cases hy : y ∈ LinearMap.range T
  · obtain ⟨v, hv⟩ := hy
    refine ⟨v, fun w hw => ?_⟩
    have := congrFun hv ⟨w, hw⟩
    simpa [T, y] using this
  · exfalso
    obtain ⟨l, hl, hl0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    let c : I → ZMod p := fun w => l (fun j => if w = j then 1 else 0)
    let u : Module.Dual (ZMod p) M := ∑ w : I, c w • (w : Module.Dual (ZMod p) M)
    have hlx : ∀ x : I → ZMod p, l x = ∑ w : I, x w * c w := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ l x]
      simp [c, smul_eq_mul]
    have hu : u = 0 := by
      ext v
      have h1 : l (T v) = 0 := by
        have : l (T v) ∈ Submodule.map l (LinearMap.range T) :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self T v)
        rw [hl0] at this
        exact (Submodule.mem_bot (ZMod p)).mp this
      rw [hlx] at h1
      simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      rw [← h1]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [T, mul_comm]
    apply hl
    rw [hlx]
    have h2 : g u = ∑ w : I, c w * g w := by
      simp [u, map_sum, smul_eq_mul]
    rw [hu, map_zero] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [y, mul_comm]

open TopologicalSpace in
private lemma aux_separable (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (ZMod p) M] [Countable M] :
    SeparableSpace (OMA.S_mo_462388_c2.dualGroup p (Module.Dual (ZMod p) M)) := by
  classical
  let G := OMA.S_mo_462388_c2.dualGroup p (Module.Dual (ZMod p) M)
  let Φ : M → G := fun v =>
    ⟨fun w => w v, (aux_mem_iff p _).mpr ⟨Module.Dual.eval (ZMod p) M v, rfl⟩⟩
  refine ⟨⟨Set.range Φ, Set.countable_range Φ, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨f, hf⟩
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ht (f : Module.Dual (ZMod p) M → ZMod p) hf
  obtain ⟨g, hg⟩ := (aux_mem_iff p _).mp f.2
  obtain ⟨v, hv⟩ := aux_eval p M I g
  refine ⟨Φ v, ?_, ⟨v, rfl⟩⟩
  show (Φ v : Module.Dual (ZMod p) M → ZMod p) ∈ t
  apply hsub
  intro w hw
  have h1 : (Φ v : Module.Dual (ZMod p) M → ZMod p) w = g w := hv w hw
  have h2 : (g : Module.Dual (ZMod p) M → ZMod p) w = (f : Module.Dual (ZMod p) M → ZMod p) w :=
    congrFun hg w
  rw [h1, h2]
  exact (hu w hw).2

/-- The dual of `V p` is uncountable. -/
private lemma aux_uncountable (p : ℕ) [Fact p.Prime] :
    ¬ Countable (Module.Dual (ZMod p) (ℕ →₀ ZMod p)) := by
  intro hc
  let ι : (ℕ → ZMod p) → Module.Dual (ZMod p) (ℕ →₀ ZMod p) :=
    fun f => Finsupp.linearCombination (ZMod p) f
  have hι : Function.Injective ι := by
    intro f g hfg
    funext i
    have := LinearMap.congr_fun hfg (Finsupp.single i 1)
    simpa [ι] using this
  have hc2 : Countable (ℕ → ZMod p) := hι.countable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → ZMod p)
  obtain ⟨n, hn⟩ := he (fun j => e j j + 1)
  have := congrFun hn n
  simp at this

open TopologicalSpace in
private lemma aux_not_metrizable (p : ℕ) [Fact p.Prime] :
    ¬ MetrizableSpace
      (OMA.S_mo_462388_c2.dualGroup p (Module.Dual (ZMod p) (ℕ →₀ ZMod p))) := by
  intro hmet
  classical
  let W := Module.Dual (ZMod p) (ℕ →₀ ZMod p)
  let G := OMA.S_mo_462388_c2.dualGroup p W
  obtain ⟨B, hB⟩ := (nhds (0 : G)).exists_antitone_basis
  have hpi : ∀ n, ∃ I : Set W, I.Finite ∧ ∀ h : G, (∀ i ∈ I, (h : W → ZMod p) i = 0) →
      h ∈ B n := by
    intro n
    have hmem : B n ∈ nhds (0 : G) := hB.toHasBasis.mem_of_mem trivial
    rw [mem_nhds_subtype] at hmem
    obtain ⟨t, ht, hts⟩ := hmem
    rw [nhds_pi, Filter.mem_pi] at ht
    obtain ⟨I, hI, s, hs, hIs⟩ := ht
    refine ⟨I, hI, fun h hh => hts (hIs fun i hi => ?_)⟩
    have : ((0 : G) : W → ZMod p) i ∈ s i := mem_of_mem_nhds (hs i)
    rw [show ((h : G) : W → ZMod p) i = ((0 : G) : W → ZMod p) i by rw [hh i hi]; rfl]
    exact this
  choose I hIfin hIsub using hpi
  have hcount : (⋃ n, I n).Countable := Set.countable_iUnion (fun n => (hIfin n).countable)
  have hspan : Submodule.span (ZMod p) (⋃ n, I n) ≠ ⊤ := by
    intro htop
    apply aux_uncountable p
    have hc : Countable (⋃ n, I n) := hcount.to_subtype
    have hr : Set.range (Finsupp.linearCombination (ZMod p)
        ((↑) : (⋃ n, I n) → W)) = Set.univ := by
      have := Finsupp.range_linearCombination (ZMod p) (v := ((↑) : (⋃ n, I n) → W))
      rw [Subtype.range_coe, htop] at this
      rw [← LinearMap.coe_range, this]
      rfl
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : (Set.univ : Set W).Countable := hr ▸ Set.countable_range _
    exact Set.countable_univ_iff.mp this
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 ∉ Submodule.span (ZMod p) (⋃ n, I n) := by
    by_contra hall
    push Not at hall
    exact hspan (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨l, hl, hl0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw0 inferInstance
  have hlS : ∀ n, ∀ i ∈ I n, l i = 0 := by
    intro n i hi
    have : l i ∈ Submodule.map l (Submodule.span (ZMod p) (⋃ n, I n)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_iUnion.mpr ⟨n, hi⟩))
    rw [hl0] at this
    exact (Submodule.mem_bot (ZMod p)).mp this
  let gl : G := ⟨(l : W → ZMod p), (aux_mem_iff p _).mpr ⟨l, rfl⟩⟩
  have hWn : {h : G | (h : W → ZMod p) w0 = 0} ∈ nhds (0 : G) := by
    have hcont : Continuous (fun h : G => (h : W → ZMod p) w0) :=
      (continuous_apply w0).comp continuous_subtype_val
    exact (hcont.isOpen_preimage {0} (isOpen_discrete _)).mem_nhds rfl
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hWn
  have hg : gl ∈ B n := hIsub n gl (fun i hi => hlS n i hi)
  exact hl (hn hg)

theorem OMA.solution : type_of% @OMA.S_mo_462388_c2.main := by
  intro p _
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Countable (ℕ →₀ ZMod p) := inferInstance
  have : TopologicalSpace.MetrizableSpace ((ℕ →₀ ZMod p) → ZMod p) := inferInstance
  refine ⟨⟨aux_compact p _, inferInstance, inferInstance, inferInstance,
    Topology.IsEmbedding.subtypeVal.metrizableSpace⟩,
    ⟨aux_compact p _, inferInstance, inferInstance, inferInstance, ?_, aux_not_metrizable p⟩⟩
  exact aux_separable p (ℕ →₀ ZMod p)
