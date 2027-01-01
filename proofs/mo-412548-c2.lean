import OMAStatements.S_mo_412548_c2

theorem OMA.solution : type_of% @OMA.S_mo_412548_c2.main := by
  intro K _ _ h
  rintro ⟨P, inv, char⟩
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  let f : ℕ → K := fun n => n
  let g : ℕ → K := fun n => a ^ n
  have fd (i j : ℕ) (hij : i < j) : 1 ≤ dist (f j) (f i) := by
    unfold f
    rw [dist_eq_norm, ← Nat.cast_sub hij.le, h _ (Nat.sub_ne_zero_of_lt hij)]
  have gd (i j : ℕ) (hij : i < j) : 1 ≤ dist (g j) (g i) := by
    have t := IsUltrametricDist.dist_triangle_max (g j) (g i) 0
    rw [dist_zero_right, dist_zero_right] at t
    have lt : ‖g i‖ < ‖g j‖ := by
      simp only [g, norm_pow]
      exact pow_right_strictMono₀ ha hij
    have le : 1 ≤ ‖g i‖ := by
      simp only [g, norm_pow]
      exact one_le_pow₀ ha.le
    exact (le.trans lt.le).trans ((le_max_iff.mp t).resolve_right lt.not_ge)
  have emb (u : ℕ → K) (d : ∀ i j, i < j → 1 ≤ dist (u j) (u i)) :
      Topology.IsClosedEmbedding u := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one
    intro i j hij
    rcases lt_or_gt_of_ne hij with l | l
    · rw [dist_comm]
      exact d i j l
    · exact d j i l
  have F := emb f fd
  have G := emb g gd
  have b : Bornology.IsBounded (Set.range f) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : K)).mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hn : n = 0
    · simp [hn, f]
    · exact (h n hn).le
  have e := F.isEmbedding.toHomeomorph.symm.trans G.isEmbedding.toHomeomorph
  have p := (inv _ _ ⟨e⟩).mp ((char _).mpr ⟨F.isClosed_range, b⟩)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : K)).mp ((char _).mp p).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r ha
  have bound := hr (Set.mem_range_self n)
  rw [Metric.mem_closedBall, dist_zero_right] at bound
  exact hn.not_ge (by simpa only [g, norm_pow] using bound)
