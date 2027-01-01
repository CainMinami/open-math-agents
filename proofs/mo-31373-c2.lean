import OMAStatements.S_mo_31373_c2

/-!
Lazar 与 Somerset 的商空间判据。这里用可数基和紧覆盖直接证明其 Theorem 2.3
中所需的单点纤维稠密性，再对单点纤维证明 Proposition 4.1 所需的方向。
-/

open Set Filter Topology TopologicalSpace

namespace OMA.S_mo_31373_c2

variable {Y X : Type} [MetricSpace Y] [LocallyCompactSpace Y]
  [TopologicalSpace X] [T2Space X] {q : Y → X}

/-- 闭集 C 的饱和集的内部包含于 C，否则可删去一个非空开集而仍然满射。 -/
private theorem interior_saturation_subset (hq : QuasiIrreducible q)
    {C : Set Y} (hC : IsClosed C) : interior (q ⁻¹' (q '' C)) ⊆ C := by
  let V := interior (q ⁻¹' (q '' C))
  have hfull : q '' (C ∪ Vᶜ) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := hq.2.1 x
    by_cases hy : y ∈ V
    · have h : y ∈ q ⁻¹' (q '' C) := interior_subset hy
      exact image_mono subset_union_left h
    · exact ⟨y, Or.inr hy, rfl⟩
  have hall : C ∪ Vᶜ = univ := hq.2.2 _ (hC.union isOpen_interior.isClosed_compl) hfull
  intro y hy
  have h : y ∈ C ∪ Vᶜ := hall.symm ▸ mem_univ y
  exact h.elim id fun hn => (hn hy).elim

/-- 在可数个紧集的饱和集的边界之外，每个纤维只有一个点。 -/
private theorem dense_singleton_fibres [SeparableSpace Y] (hq : QuasiIrreducible q) :
    Dense {y : Y | ∀ z, q z = q y → z = y} := by
  obtain ⟨B, hB⟩ := exists_seq_basis Y
  let K (i : ℕ × ℕ) := compactCovering Y i.1 \ B i.2
  have hK (i : ℕ × ℕ) : IsCompact (K i) :=
    (isCompact_compactCovering Y i.1).diff (hB.isOpen (mem_range_self i.2))
  let F (i : ℕ × ℕ) := q ⁻¹' (q '' K i)
  have hF (i : ℕ × ℕ) : IsClosed (F i) :=
    ((hK i).image hq.1).isClosed.preimage hq.1
  have hd : Dense (⋂ i, (frontier (F i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hF i)))
  apply hd.mono
  intro y hy z hz
  by_contra hne
  obtain ⟨n, hn⟩ := exists_mem_compactCovering z
  obtain ⟨_, ⟨m, rfl⟩, hym, hm⟩ :=
    hB.isOpen_iff.mp (isClosed_singleton (x := z)).isOpen_compl y
      (show y ∈ ({z} : Set Y)ᶜ from Ne.symm hne)
  have hzK : z ∈ K (n, m) := ⟨hn, fun h => hm h rfl⟩
  have hyF : y ∈ F (n, m) := ⟨z, hzK, hz⟩
  have hyInt := (mem_interior_iff_notMem_frontier hyF).mpr (mem_iInter.mp hy (n, m))
  exact (interior_saturation_subset hq (hK (n, m)).isClosed hyInt).2 hym

/-- 若某子序列避开紧邻域的像，则其值域的原像是闭的。商拓扑迫使值域
本身闭，与子序列收敛到被避开的点矛盾。 -/
private theorem compact_type_of_singleton (hq : IsQuotientMap q)
    {y : Y} (hy : ∀ z, q z = q y → z = y) : IsOfCompactType (q y) := by
  obtain ⟨C, hC, hyC⟩ := exists_compact_mem_nhds y
  refine ⟨q '' C, hC.image hq.continuous, ?_⟩
  intro u hu
  by_contra h
  obtain ⟨φ, hφ, hmiss⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let v := u ∘ φ
  have hv : Tendsto v atTop (𝓝 (q y)) := hu.comp hφ.tendsto_atTop
  have havoid : ∀ z, q z ∈ range v → z ∉ C := by
    rintro z ⟨n, hn⟩ hz
    exact hmiss n ⟨z, hz, hn.symm⟩
  have heq : q ⁻¹' range v = (q ⁻¹' insert (q y) (range v)) ∩ (interior C)ᶜ := by
    ext z
    constructor
    · intro hz
      exact ⟨Or.inr hz, fun hzi => havoid z hz (interior_subset hzi)⟩
    · rintro ⟨hz, hzi⟩
      rcases hz with hz | hz
      · exact (hzi ((hy z hz).symm ▸ mem_interior_iff_mem_nhds.mpr hyC)).elim
      · exact hz
  have hclosed : IsClosed (range v) := by
    apply (isQuotientMap_iff_isClosed.mp hq).2 (range v) |>.mpr
    rw [heq]
    exact (hv.isCompact_insert_range.isClosed.preimage hq.continuous).inter
      isOpen_interior.isClosed_compl
  have hyn : q y ∈ range v :=
    hclosed.mem_of_tendsto hv (Eventually.of_forall fun n => mem_range_self n)
  exact havoid y hyn (mem_of_mem_nhds hyC)

end OMA.S_mo_31373_c2

open OMA.S_mo_31373_c2

theorem OMA.solution : type_of% @OMA.S_mo_31373_c2.main := by
  rintro X tX hX ⟨Y, mY, lcY, sepY, q, hirr, hq⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨y, rfl⟩ := hirr.2.1 x
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_singleton_fibres hirr y)
  exact ⟨q ∘ u, fun n => compact_type_of_singleton hq (hu n),
    (hirr.1.tendsto y).comp hlim⟩
