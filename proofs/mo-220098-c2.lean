import OMAStatements.S_mo_220098_c2
open OMA.S_mo_220098_c2 Filter Topology Metric
open scoped Matrix.Norms.Elementwise

private theorem runs {n : ℕ} {D : Set (Mat n)} (f : Mat n → ℝ) (s : ℕ → Mat n)
    (hs : ∀ i, s i ∈ D) (R k : ℕ) :
    search f s R k ∈ D ∩ closedBall (s 0) R ∧
    ∀ i ≤ k, dist (s i) (s 0) ≤ R → f (s i) ≤ f (search f s R k) := by
  induction k with
  | zero =>
    rw [search]
    exact ⟨⟨hs 0, mem_closedBall_self (Nat.cast_nonneg _)⟩, by simp⟩
  | succ k ih =>
    rw [search]
    split
    · next h =>
      refine ⟨⟨hs _, h.1⟩, fun i hi hd => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact le_rfl
      · exact (ih.2 i (Nat.le_of_lt_succ hi) hd).trans h.2.le
    · next h =>
      refine ⟨ih.1, fun i hi hd => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact le_of_not_gt fun ht => h ⟨hd, ht⟩
      · exact ih.2 i (Nat.le_of_lt_succ hi) hd

private theorem closedPSD (n : ℕ) : IsClosed {X : Mat n | X.PosSemidef} := by
  unfold Matrix.PosSemidef Matrix.IsHermitian
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun x => ?_)
  · fun_prop
  · refine isClosed_le continuous_const ?_
    unfold Finsupp.sum
    fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_220098_c2.main := by
  intro n m _ A b f hc hf D hu
  obtain ⟨X, hX, uniq⟩ := hu
  have hd : IsClosed D := by
    have he : D = {Y : Mat n | Y.PosSemidef ∧ f Y ≤ 1} ∩ {Y | A Y = b} := by
      ext Y
      simp only [D, feasible, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [he]
    exact ((closedPSD n).isClosed_le hf continuousOn_const).inter
      (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  refine ⟨?_, ?_, ?_⟩
  · intro U hU V hV a c ha hcv hac
    have ht := hc.convex_le 1 (show U ∈ _ from ⟨hU.1, hU.2.2⟩)
      (show V ∈ _ from ⟨hV.1, hV.2.2⟩) ha hcv hac
    refine ⟨ht.1, ?_, ht.2⟩
    rw [map_add, map_smul, map_smul, hU.2.1, hV.2.1, ← add_smul, hac, one_smul]
  · choose p hp he using fun Q => hd.exists_infDist_eq_dist ⟨X, hX.1⟩ Q
    exact ⟨p, fun Q => ⟨hp Q, fun Y hY => (he Q).ge.trans (infDist_le_dist_of_mem hY)⟩⟩
  · intro p hp q hq
    let s := p ∘ q
    have hs : ∀ i, s i ∈ D := fun i => (hp (q i)).1
    refine ⟨X, hX, fun R k => (runs f s hs R k).1.1, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (dist X (s 0))
    filter_upwards [eventually_ge_atTop N] with R hR
    have hr : dist X (s 0) < (R : ℝ) := hN.trans_le (by exact_mod_cast hR)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K := (D ∩ closedBall (s 0) (R : ℝ)) \ ball X ε
    have hK : IsCompact K :=
      ((isCompact_closedBall _ _).inter_left hd).diff isOpen_ball
    by_cases hn : K.Nonempty
    · obtain ⟨Y, hy, hmax⟩ := hK.exists_isMaxOn hn
        (hf.mono fun Z hz => hz.1.1.1)
      have hyx : f Y < f X := by
        apply lt_of_not_ge
        intro h
        have he := uniq Y ⟨hy.1.1, fun Z hz => (hX.2 Z hz).trans h⟩
        exact hy.2 (by rw [he]; exact mem_ball_self hε)
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hf X hX.1.1)
        _ (sub_pos.mpr hyx)
      obtain ⟨i, hi⟩ := hq.exists_dist_lt X
        (half_pos (lt_min hδ (sub_pos.mpr hr)))
      have hnear : dist (s i) X < min δ ((R : ℝ) - dist X (s 0)) := by
        have hp' : dist (s i) (q i) ≤ dist X (q i) := by
          rw [dist_comm, dist_comm X]
          exact (hp (q i)).2 X hX.1
        linarith [dist_triangle (s i) (q i) X, dist_comm X (q i)]
      obtain ⟨hdist, hin⟩ := lt_min_iff.mp hnear
      have hiR : dist (s i) (s 0) ≤ (R : ℝ) := by
        linarith [dist_triangle (s i) X (s 0)]
      have hgood : f Y < f (s i) := by
        have hh := hcont (hs i).1 hdist
        rw [Real.dist_eq, abs_lt] at hh
        linarith
      filter_upwards [eventually_ge_atTop i] with k hk
      by_contra hout
      exact (hgood.trans_le ((runs f s hs R k).2 i hk hiR)).not_ge
        (hmax (show search f s R k ∈ K from ⟨(runs f s hs R k).1, hout⟩))
    · exact Eventually.of_forall fun k => by
        by_contra hout
        exact hn ⟨_, (runs f s hs R k).1, hout⟩
