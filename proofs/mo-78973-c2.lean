import OMAStatements.S_mo_78973_c2

open Finset OMA.S_mo_78973_c2

private theorem cover {n : ℕ} {F : Finset (Fin n × Fin n)}
    (hc : connected F = true) (hn : 1 < n) : n ≤ 2 * F.card := by
  simp only [connected, decide_eq_true_eq] at hc
  have hs : (univ : Finset (Fin n)) ⊆ F.image Prod.fst ∪ F.image Prod.snd := by
    intro v _
    have hne : ({v} : Finset (Fin n)) ≠ univ := by
      intro h
      have := congrArg Finset.card h
      simp at this
      omega
    obtain ⟨e, he, hx⟩ := hc.2 {v} (singleton_nonempty _) hne
    simp only [mem_singleton] at hx
    by_cases h : e.2 = v
    · exact mem_union_right _ (mem_image.mpr ⟨e, he, h⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨e, he, hx.mpr h⟩)
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simpa [two_mul] using h

private theorem small {n k : ℕ} {E : Finset (Fin n × Fin n)}
    (hp : 0 < N E k) : n ≤ 2 * k + 1 := by
  obtain ⟨F, hF⟩ := card_pos.mp hp
  obtain ⟨hf, hc⟩ := mem_filter.mp hF
  have hk := (mem_powersetCard.mp hf).2
  by_cases hn : 1 < n
  · have := cover hc hn
    omega
  · omega

private theorem complete (n : ℕ) (hn : 0 < n) : connected (edges n) = true := by
  simp only [connected, decide_eq_true_eq]
  refine ⟨hn, ?_⟩
  intro S hS hne
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  rcases lt_or_gt_of_ne (show a ≠ b from fun h => hb (h ▸ ha)) with h | h
  · exact ⟨(a,b), by simp [edges, h], by simp [ha, hb]⟩
  · exact ⟨(b,a), by simp [edges, h], by simp [ha, hb]⟩

theorem OMA.solution : type_of% @OMA.S_mo_78973_c2.main := by
  intro i j hij n E he hc
  have zero : 0 ∈ values i j 0 := by
    let m := 2 * j + 1
    have hz (k : ℕ) (hk : k ≤ j) : N (edges m) k = 0 := by
      by_contra! h
      have hp := small (Nat.pos_of_ne_zero h)
      have hn : 1 < m := by unfold m; omega
      obtain ⟨F, hF⟩ := card_pos.mp (show 0 < N (edges m) k from Nat.pos_of_ne_zero h)
      obtain ⟨hf, hconn⟩ := mem_filter.mp hF
      have := cover hconn hn
      have := (mem_powersetCard.mp hf).2
      unfold m at *
      omega
    exact mem_biUnion.mpr ⟨m, mem_range.mpr (by unfold m; omega),
      mem_image.mpr ⟨edges m, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
        complete m (by unfold m; omega), hz j le_rfl⟩, hz i hij.le⟩⟩
  obtain ⟨x, hx, hle⟩ : ∃ x ∈ values i j (N E j), x ≤ N E i := by
    by_cases h : N E j = 0
    · exact ⟨0, by rw [h]; exact zero, Nat.zero_le _⟩
    have hn := small (Nat.pos_of_ne_zero h)
    exact ⟨N E i, mem_biUnion.mpr ⟨n, mem_range.mpr (by omega),
      mem_image.mpr ⟨E, mem_filter.mpr ⟨mem_powerset.mpr he, hc, rfl⟩, rfl⟩⟩, le_rfl⟩
  have hv : (values i j (N E j)).Nonempty := ⟨x, hx⟩
  unfold bound
  rw [dif_pos hv]
  refine ⟨(min'_le _ _ hx).trans hle, ?_⟩
  obtain ⟨m, hm, hy⟩ := mem_biUnion.mp (min'_mem _ hv)
  obtain ⟨H, hH, heq⟩ := mem_image.mp hy
  obtain ⟨hs, hconn, hj⟩ := mem_filter.mp hH
  exact ⟨m, H, Nat.le_of_lt_succ (mem_range.mp hm), mem_powerset.mp hs, hconn, hj, heq⟩
