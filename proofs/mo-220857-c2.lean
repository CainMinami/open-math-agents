import OMAStatements.S_mo_220857_c2

open OMA.S_mo_220857_c2

theorem OMA.solution : type_of% @OMA.S_mo_220857_c2.main := by
  classical
  intro n N K c p r
  have strict : ∀ s t : Finset (Fin N), reach c p s < reach c p t →
      cost c p s < cost c p t := by
    intro s t h
    obtain ⟨j, hj, far⟩ : ∃ j ∈ t, reach c p s < nndist (c j) p := by
      by_contra! hn
      exact h.not_ge (Finset.sup_le hn)
    have higher (i : Fin N) (hi : i ∈ s) : level c p i < level c p j := by
      have closer : nndist (c i) p < nndist (c j) p :=
        lt_of_le_of_lt (Finset.le_sup (f := fun a => nndist (c a) p) hi) far
      unfold level
      apply Finset.card_lt_card
      constructor
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp ha).2).trans closer⟩
      · intro sub
        have bad := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, closer⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp bad).2
    -- One farther center costs more than all the nearer choices combined.
    let w := (N + 1) ^ level c p j
    have size : s.card < N + 1 := Nat.lt_succ_of_le (by simpa using s.card_le_univ)
    have bound : cost c p s * (N + 1) < w * (N + 1) := by
      unfold cost
      rw [Finset.sum_mul]
      calc
        _ ≤ s.card • w := by
          apply Finset.sum_le_card_nsmul
          intro i hi
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (Nat.succ_pos N) (higher i hi)
        _ < w * (N + 1) := by
          rw [smul_eq_mul, mul_comm w]
          exact Nat.mul_lt_mul_of_pos_right size (pow_pos (Nat.succ_pos N) _)
    have small : cost c p s < w := by
      by_contra! hn
      exact bound.not_ge (Nat.mul_le_mul_right _ hn)
    exact small.trans_le (Finset.single_le_sum
      (f := fun i => (N + 1) ^ level c p i) (fun _ _ => Nat.zero_le _) hj)
  refine ⟨strict, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, hu⟩
    let F := Finset.univ.filter (feasible c r K)
    have mem (s) : s ∈ F ↔ feasible c r K s := by simp [F]
    obtain ⟨s, hs, hmin⟩ := F.exists_min_image (cost c p) ⟨u, (mem u).mpr hu⟩
    exact ⟨s, (mem s).mp hs, fun t ht => hmin t ((mem t).mpr ht)⟩
  · rintro ⟨s, hs, _⟩
    exact ⟨s, hs⟩
  · intro s _ best t ht
    exact le_of_not_gt fun h => (strict t s h).not_ge (best t ht)
