import OMAStatements.S_mo_227829_c2

namespace OMA.S_mo_227829_c2_proof

open OMA.S_mo_227829_c2 Filter Topology

/-- A countable locally compact `T2` topological group is discrete (by Baire category). -/
lemma discrete_of_countable_locallyCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Countable G] [LocallyCompactSpace G] :
    DiscreteTopology G := by
  have hbaire : BaireSpace G := inferInstance
  have hunion : (⋃ g : G, ({g} : Set G)) = Set.univ := by
    ext g; simp
  have hnot : ¬ ∀ g : G, interior ({g} : Set G) = ∅ := by
    intro hall
    have hdense : Dense (⋂ g : G, ({g}ᶜ : Set G)) :=
      dense_iInter_of_isOpen (fun g => isClosed_singleton.isOpen_compl)
        (fun g => by rw [dense_iff_closure_eq, closure_compl, hall g, Set.compl_empty])
    have hempty : (⋂ g : G, ({g}ᶜ : Set G)) = ∅ := by
      ext x; simp
    rw [hempty] at hdense
    have := hdense 1
    simp [closure_empty] at this
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  obtain ⟨x, hx⟩ := hg
  have hxg : x = g := Set.mem_singleton_iff.mp (interior_subset hx)
  rw [hxg] at hx
  have hopen_g : IsOpen ({g} : Set G) := by
    rw [← interior_eq_iff_isOpen]
    exact Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hx)
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  have hpre : (fun z : G => g * y⁻¹ * z) ⁻¹' ({g} : Set G) = {y} := by
    ext z; simp [mul_assoc, inv_mul_eq_one, eq_comm]
  rw [← hpre]
  exact hopen_g.preimage (continuous_const.mul continuous_id)

lemma padic_countable_lc_sub_eq_bot (H : Subgroup (Multiplicative ℚ_[2]))
    (hcount : (H : Set (Multiplicative ℚ_[2])).Countable)
    (hlc : LocallyCompactSpace H) :
    H = ⊥ := by
  have : Countable H := hcount.to_subtype
  have : DiscreteTopology H := discrete_of_countable_locallyCompact
  ext x
  simp only [Subgroup.mem_bot]
  constructor
  · intro hx
    have h1 : IsOpen ({(1 : H)} : Set H) := isOpen_discrete _
    rw [isOpen_induced_iff] at h1
    rcases h1 with ⟨U, hUopen, hUeq⟩
    have h1U : (1 : Multiplicative ℚ_[2]) ∈ U := by
      have : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := by rw [hUeq]; exact Set.mem_singleton _
      exact this
    -- In `ℚ_[2]`, `2^k * x → 0` as `k → ∞`.
    let q : ℚ_[2] := Multiplicative.toAdd x
    have h0U : (0 : ℚ_[2]) ∈ (Multiplicative.ofAdd ⁻¹' U : Set ℚ_[2]) := h1U
    have hopenQ : IsOpen (Multiplicative.ofAdd ⁻¹' U : Set ℚ_[2]) := hUopen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopenQ 0 h0U
    have htend : Tendsto (fun k : ℕ => ((2 : ℚ_[2]) ^ k) * q) atTop (𝓝 0) := by
      have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
        rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
        norm_num
      have hpow : Tendsto (fun k : ℕ => (2 : ℚ_[2]) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2
      simpa using hpow.mul_const q
    have hev := (Metric.tendsto_nhds.mp htend) ε hε
    obtain ⟨k, hk⟩ := hev.exists
    have hmem : Multiplicative.ofAdd (((2 : ℚ_[2]) ^ k) * q) ∈ U := hball hk
    have hpowH : x ^ (2 ^ k) ∈ H := Subgroup.pow_mem H hx (2 ^ k)
    have hpow_eq : x ^ (2 ^ k) = Multiplicative.ofAdd (((2 : ℚ_[2]) ^ k) * q) := by
      change Multiplicative.ofAdd ((2 ^ k : ℕ) • q) = _
      simp [nsmul_eq_mul]
    have hin : (⟨x ^ (2 ^ k), hpowH⟩ : H) ∈ (Subtype.val ⁻¹' U : Set H) := by
      change x ^ (2 ^ k) ∈ U
      rw [hpow_eq]
      exact hmem
    rw [hUeq, Set.mem_singleton_iff] at hin
    have hval : x ^ (2 ^ k) = 1 := congrArg Subtype.val hin
    rw [hpow_eq] at hval
    have hq0 : ((2 : ℚ_[2]) ^ k) * q = 0 := hval
    have h2ne : (2 : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hq : q = 0 := (mul_eq_zero.mp hq0).resolve_left h2ne
    exact hq
  · rintro rfl
    exact H.one_mem

end OMA.S_mo_227829_c2_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829_c2.main) := by
  intro h
  open OMA.S_mo_227829_c2_proof in
  obtain ⟨H, _, hcount, hlc, _, hdense⟩ := h (Multiplicative ℚ_[2])
  have hbot : ∀ n, H n = ⊥ := fun n => padic_countable_lc_sub_eq_bot (H n) (hcount n) (hlc n)
  have hunion : (⋃ n, (H n : Set (Multiplicative ℚ_[2]))) = {1} := by
    ext x
    simp [hbot]
  rw [hunion] at hdense
  have hclosed : IsClosed ({(1 : Multiplicative ℚ_[2])} : Set (Multiplicative ℚ_[2])) :=
    isClosed_singleton
  have huniv : ({(1 : Multiplicative ℚ_[2])} : Set (Multiplicative ℚ_[2])) = Set.univ :=
    hclosed.closure_eq.symm.trans hdense.closure_eq
  have hmem : Multiplicative.ofAdd (1 : ℚ_[2]) ∈ ({(1 : Multiplicative ℚ_[2])} : Set _) := by
    rw [huniv]; trivial
  have : (1 : ℚ_[2]) = 0 := hmem
  exact one_ne_zero this
