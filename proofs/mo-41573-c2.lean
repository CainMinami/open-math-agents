import OMAStatements.S_mo_41573_c2

open Set OMA.S_mo_41573_c2

theorem OMA.solution : type_of% @OMA.S_mo_41573_c2.main := by
  intro U ho hd
  let start : Stage U := ⟨0, 0, 1, zero_lt_one, by simp⟩
  have advance (p : Stage U) : ∃ q : Stage U,
      q.level = p.level + 1 ∧ RefinesAfter p q := by
    obtain ⟨x, hx, hi⟩ := (hd p.level).exists_between p.proper
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (((ho p.level).inter isOpen_Ioo).mem_nhds ⟨hx, hi⟩)
    obtain ⟨y, hxy, hy⟩ := exists_between hab.2
    have hs : Icc x y ⊆ U p.level ∩ Ioo p.left p.right :=
      fun _ hz => hsub ⟨hab.1.trans_le hz.1, hz.2.trans_lt hy⟩
    have ht : Icc x y ⊆ Icc p.left p.right := fun _ hz =>
      Ioo_subset_Icc_self (hs hz).2
    refine ⟨⟨p.level + 1, x, y, hxy, ?_⟩, rfl, Nat.lt_succ_self _, ht⟩
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact ht.trans (p.inside k h)
    · exact fun _ hz => (hs hz).1
  constructor
  · constructor
    · choose step hstep using advance
      let f : ℕ → Stage U := Nat.rec start (fun _ p => step p)
      refine ⟨f, ?_, antitone_nat_of_succ_le (fun n => (hstep (f n)).2.2)⟩
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact (hstep (f n)).1.trans (congrArg Nat.succ ih)
    · rintro f ⟨hl, hm⟩
      have cross (i j : ℕ) : (f i).left ≤ (f j).right := by
        rcases le_total i j with h | h
        · exact (hm h (right_mem_Icc.mpr (f j).proper.le)).1
        · exact (hm h (left_mem_Icc.mpr (f i).proper.le)).2
      have ub (j : ℕ) : (f j).right ∈ upperBounds (range fun i => (f i).left) := by
        rintro _ ⟨i, rfl⟩
        exact cross i j
      refine mem_iInter.mpr fun k => (f (k+1)).inside k (by rw [hl]; omega) ?_
      exact ⟨le_csSup ⟨_, ub 0⟩ (mem_range_self (k+1)),
        csSup_le (range_nonempty _) (ub (k+1))⟩
  · refine ⟨⟨_, maxChain_spec⟩, ?_⟩
    intro C hc
    have hn := hc.nonempty_iff.mp ⟨start⟩
    have high (k : ℕ) : ∃ p ∈ C, k < p.level := by
      by_contra! bound
      have hb : BddAbove (Stage.level '' C) := ⟨k, by
        rintro _ ⟨p, hp, rfl⟩
        exact bound p hp⟩
      obtain ⟨p, hp, he⟩ := Nat.sSup_mem (hn.image Stage.level) hb
      have top (r : Stage U) (hr : r ∈ C) : r.level ≤ p.level :=
        he.symm ▸ le_csSup hb (mem_image_of_mem Stage.level hr)
      obtain ⟨q, _, hq⟩ := advance p
      have ins : IsChain RefinesAfter (insert q C) := by
        apply hc.1.insert
        intro r hr _
        right
        by_cases e : r = p
        · exact e.symm ▸ hq
        rcases hc.1 hr hp e with h | h
        · exact ⟨h.1.trans hq.1, hq.2.trans h.2⟩
        · exact False.elim ((top r hr).not_gt h.1)
      have hmem : q ∈ C := by
        rw [hc.2 ins (subset_insert q C)]
        exact mem_insert _ _
      exact (top q hmem).not_gt hq.1
    refine ⟨high, ?_⟩
    letI : Nonempty C := hn.to_subtype
    let I (p : C) := Icc p.val.left p.val.right
    have dir : Directed (· ⊇ ·) I := by
      intro p q
      by_cases e : p.val = q.val
      · cases Subtype.ext e
        exact ⟨p, subset_rfl, subset_rfl⟩
      rcases hc.1 p.property q.property e with h | h
      · exact ⟨q, h.2, subset_rfl⟩
      · exact ⟨p, subset_rfl, h.2⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      I dir (fun p => nonempty_Icc.mpr p.val.proper.le)
      (fun _ => isCompact_Icc) (fun _ => isClosed_Icc)
    have hall (p : Stage U) (hp : p ∈ C) : x ∈ Icc p.left p.right :=
      mem_iInter.mp hx ⟨p, hp⟩
    refine ⟨x, mem_iInter.mpr ?_, hall⟩
    intro k
    obtain ⟨p, hp, hk⟩ := high k
    exact p.inside k hk (hall p hp)
