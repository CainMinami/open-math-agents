import OMAStatements.S_mo_378850_c2

open Cardinal Set Filter
open scoped Cardinal Topology

namespace OMA.S_mo_378850_c2

private def piece (b : Set ℕ) (x : G) : Set G := {f | ∀ n ∈ b, f n = x n}

private theorem affine_piece (b : Set ℕ) (x : G) : Affine (piece b x) := by
  let H : AddSubgroup G :=
    { carrier := piece b 0
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro f g hf hg n hn
        simp [hf n hn, hg n hn]
      neg_mem' := by
        intro f hf n hn
        simp [hf n hn] }
  refine ⟨H, x, 0, ?_⟩
  ext f
  constructor
  · intro hf
    refine ⟨f - x, ?_, by abel_nf⟩
    change ∀ n ∈ b, (f - x) n = (0 : G) n
    intro n hn
    simp [hf n hn]
  · rintro ⟨g, hg, rfl⟩ n hn
    have h : g n = 0 := hg n hn
    simp [h]

private theorem thin {b : Set ℕ} (hb : b.Infinite) (x : G) :
    IsNowhereDense (piece b x) := by
  have hc : IsClosed (piece b x) := by
    have e : piece b x = ⋂ n ∈ b, {f : G | f n = x n} := by
      ext f
      simp [piece]
    rw [e]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply n) continuous_const
  rw [hc.isNowhereDense_iff]
  apply Set.eq_empty_of_forall_notMem
  intro f hf
  let g : ℕ → G := fun k n => if n < k then f n else x n + 1
  have ht : Tendsto g atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with k hk
    simp [g, hk]
  obtain ⟨k, hk⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp hf)).exists
  obtain ⟨n, hn, hn'⟩ := hb.exists_notMem_finset (Finset.range k)
  have he := hk n hn
  simp [g, show ¬ n < k by simpa using hn'] at he

private theorem upper {C : Set (Set G)} (h : Covers C) : covA ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, h, rfl⟩

private theorem bounds : ℵ_ 1 ≤ covA ∧ covA ≤ 𝔠 := by
  let D := Set.range (piece Set.univ)
  have hd : Covers D := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨affine_piece _ _, thin Set.infinite_univ _⟩
    · exact Set.eq_univ_of_forall fun x =>
        mem_sUnion.mpr ⟨piece Set.univ x, ⟨x, rfl⟩, fun _ _ => rfl⟩
  constructor
  · refine le_csInf ⟨#D, D, hd, rfl⟩ ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [aleph_one_le_iff]
    by_contra! h
    have : Countable C := mk_le_aleph0_iff.mp h
    have hdense : Dense (⋂ s : C, (closure (s : Set G))ᶜ) := by
      apply dense_iInter_of_isOpen (fun _ => isClosed_closure.isOpen_compl)
      intro s
      rw [dense_iff_closure_eq, closure_compl, show interior (closure s.val) = ∅
        from (hC.1 s.val s.property).2, compl_empty]
    obtain ⟨x, hx⟩ := hdense.nonempty
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp (show x ∈ ⋃₀ C by rw [hC.2]; trivial)
    exact (mem_iInter.mp hx ⟨s, hs⟩) (subset_closure hxs)
  · refine (upper hd).trans (mk_range_le.trans ?_)
    simp [G, two_power_aleph0]

private theorem small (h : SmallBase) : covA < 𝔠 := by
  obtain ⟨U, B, hfree, hmem, hbase, hB⟩ := h
  let F : B × Fin 2 → Set G := fun p => piece p.1.val (fun _ => p.2)
  have hc : Covers (Set.range F) := by
    constructor
    · rintro _ ⟨⟨b, i⟩, rfl⟩
      exact ⟨affine_piece _ _, thin (hfree _ (hmem _ b.property)) _⟩
    · apply Set.eq_univ_of_forall
      intro x
      have hex : ∃ i : Fin 2, {n | x n = i} ∈ U := by
        rcases U.mem_or_compl_mem {n | x n = 0} with hz | ho
        · exact ⟨0, hz⟩
        · refine ⟨1, ?_⟩
          have e : {n | x n = 0}ᶜ = {n | x n = 1} := by
            ext n
            change x n ≠ 0 ↔ x n = 1
            generalize x n = i
            decide +revert
          rwa [← e]
      obtain ⟨i, hi⟩ := hex
      obtain ⟨b, hb, hsub⟩ := hbase _ hi
      let p : B × Fin 2 := (⟨b, hb⟩, i)
      exact mem_sUnion.mpr ⟨F p, ⟨p, rfl⟩, fun _ hn => hsub hn⟩
  refine lt_of_le_of_lt ((upper hc).trans mk_range_le) ?_
  rw [mk_prod, lift_id, lift_id, mk_fin]
  exact lt_of_le_of_lt (mul_le_max _ _)
    (max_lt (max_lt hB ((show (↑(2 : ℕ) : Cardinal.{0}) < ℵ₀ from natCast_lt_aleph0).trans aleph0_lt_continuum)) aleph0_lt_continuum)

end OMA.S_mo_378850_c2

open OMA.S_mo_378850_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_378850_c2.main := by
  exact ⟨fun h => le_antisymm bounds.2 (h.le.trans bounds.1), small⟩
