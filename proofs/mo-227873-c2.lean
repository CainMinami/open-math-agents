import OMAStatements.S_mo_227873_c2

open OMA.S_mo_227873_c2 Filter Topology
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

private theorem rank_open (r : ℕ) :
    IsOpen {A : Matrix (Fin m) (Fin n) 𝕜 | r ≤ A.rank} := by
  classical
  refine isOpen_iff_mem_nhds.mpr fun A hA => ?_
  change r ≤ A.rank at hA
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' 𝕜 A.col
  let : Finite ι := Finite.of_injective a ha
  let : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.rank_eq_finrank_span_cols, ← hs, finrank_span_eq_card hi] at hA
  have hc : Continuous (fun B : Matrix (Fin m) (Fin n) 𝕜 => B.col ∘ a) := by
    change Continuous (fun B : Matrix (Fin m) (Fin n) 𝕜 => fun j i => B i (a j))
    fun_prop
  filter_upwards [(hc.tendsto A).eventually hi.eventually] with B hB
  rw [Matrix.rank_eq_finrank_span_cols]
  apply hA.trans
  rw [← finrank_span_eq_card hB]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem upper (A B : Matrix (Fin m) (Fin n) 𝕜) {ε : ℝ} (hε : 0 ≤ ε)
    (h : dist A B ≤ ε) : toleranceRank B ε hε ≤ A.rank := by
  classical
  unfold toleranceRank
  exact Nat.find_min' _ ⟨A, dist_comm A B ▸ h, rfl⟩

private theorem witness (B : Matrix (Fin m) (Fin n) 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ D : Matrix (Fin m) (Fin n) 𝕜, dist B D ≤ ε ∧ D.rank = toleranceRank B ε hε := by
  classical
  unfold toleranceRank
  exact Nat.find_spec (show ∃ k : ℕ, ∃ D : Matrix (Fin m) (Fin n) 𝕜, dist B D ≤ ε ∧ D.rank = k from
    ⟨B.rank, B, by simpa using hε, rfl⟩)

private theorem dense_full (A : Matrix (Fin n) (Fin n) 𝕜) {η : ℝ} (hη : 0 < η) :
    ∃ B : Matrix (Fin n) (Fin n) 𝕜, dist A B < η ∧ B.rank = n := by
  let f := fun t : 𝕜 => t • (1 : Matrix (Fin n) (Fin n) 𝕜) - -A
  have hc : Continuous (fun t => dist A (f t)) := by unfold f; fun_prop
  have hn : {t | dist A (f t) < η} ∈ 𝓝 (0 : 𝕜) :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [f] using hη))
  obtain ⟨t, ht, h⟩ := (infinite_of_mem_nhds _ hn).exists_notMem_finite (-A).finite_spectrum
  have hu : IsUnit (f t) := by
    simpa only [f, Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp h
  exact ⟨f t, ht, by simpa using Matrix.rank_of_isUnit _ hu⟩

private theorem recover (A B : Matrix (Fin m) (Fin n) 𝕜) {ε : ℝ} (hε : 0 ≤ ε)
    (h : dist A B ≤ ε)
    (sep : ∀ D : Matrix (Fin m) (Fin n) 𝕜, D.rank < A.rank → 2 * ε < dist A D) :
    toleranceRank B ε hε = A.rank := by
  refine le_antisymm (upper A B hε h) (le_of_not_gt fun hlt => ?_)
  obtain ⟨D, hd, he⟩ := witness B hε
  have := sep D (he.trans_lt hlt)
  linarith [dist_triangle A B D]

theorem OMA.solution : type_of% @OMA.S_mo_227873_c2.main := by
  intro 𝕜 inst
  constructor
  · intro m n A
    refine ⟨recover A A le_rfl (dist_self A).le ?_, fun ε hε B h => upper A B hε h, ?_⟩
    · intro D hd
      rw [mul_zero, dist_pos]
      exact fun he => hd.ne (congrArg Matrix.rank he.symm)
    intro hr
    let S := {D : Matrix (Fin m) (Fin n) 𝕜 | D.rank < A.rank}
    have hc : IsClosed S := by
      simpa only [S, Set.compl_ofPred, not_le] using
        (rank_open (𝕜 := 𝕜) (m := m) (n := n) A.rank).isClosed_compl
    have hn : S.Nonempty := ⟨0, by change Matrix.rank _ < A.rank; rwa [Matrix.rank_zero]⟩
    obtain ⟨C, hC, he⟩ := hc.exists_infDist_eq_dist hn A
    change C.rank < A.rank at hC
    have hmin : ∀ D ∈ S, dist A C ≤ dist A D := by
      intro D hd
      rw [← he]
      exact Metric.infDist_le_dist_of_mem hd
    refine ⟨C, hC, dist_pos.mpr (fun h => hC.ne (congrArg Matrix.rank h.symm)), hmin, ?_⟩
    intro ε hε
    constructor
    · intro hall
      by_contra! h
      have ha : dist A (midpoint ℝ A C) ≤ ε := by
        rw [dist_left_midpoint, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hb : dist C (midpoint ℝ A C) ≤ ε := by
        rw [dist_comm, dist_midpoint_right]
        rwa [dist_left_midpoint] at ha
      have hu := upper C _ hε hb
      rw [hall _ ha] at hu
      exact hC.not_ge hu
    · intro h B hb
      exact recover A B hε hb fun D hd => h.trans_le (hmin D hd)
  · intro n A η hη
    obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
      ((rank_open (𝕜 := 𝕜) (m := n) (n := n) A.rank).mem_nhds (show A.rank ≤ A.rank from le_rfl))
    obtain ⟨B, hb, hr⟩ := dense_full A (lt_min hη (half_pos hδ))
    obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb
    refine ⟨B, hb₁, hr, recover A B dist_nonneg le_rfl ?_⟩
    intro D hd
    by_contra! h
    apply hd.not_ge
    apply hs
    rw [Metric.mem_ball, dist_comm]
    linarith
