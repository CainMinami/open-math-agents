import OMAStatements.S_mo_78215_c2
open OMA.S_mo_78215_c2

private theorem grows (s : Finset ℕ) (b : Bool) : s ⊆ step s b :=
  Finset.subset_union_left

private theorem extendsRun (s : Finset ℕ) (w : List Bool) : s ⊆ run s w := by
  induction w generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons b w ih => exact (grows s b).trans (ih (step s b))

private theorem primesRun (s : Finset ℕ) (w : List Bool)
    (h : ∀ p ∈ s, Nat.Prime p) : ∀ p ∈ run s w, Nat.Prime p := by
  induction w generalizing s with
  | nil => exact h
  | cons b w ih =>
    apply ih (step s b)
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact h p hp
    · exact Nat.prime_of_mem_primeFactors hp

private theorem sound (P : Finset ℕ) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ P)
    (w : List Bool) (hw : w ∈ paths P s n) : run s w ⊆ P := by
  induction n generalizing s w with
  | zero =>
    simp [paths] at hw
    subst w
    exact hs
  | succ n ih =>
    rw [paths, Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hs
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hw
    split at hb
    · rename_i h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact ih _ h.2 _ hv
    · simp at hb

private theorem covers (P : Finset ℕ) (w : List Bool) (s : Finset ℕ)
    (h : run s w ⊆ P) (n : ℕ) (hn : P.card ≤ s.card + n) :
    ∃ v ∈ paths P s n, run s v = run s w := by
  induction w generalizing s n with
  | nil =>
    refine ⟨[], ?_, rfl⟩
    cases n <;> simp [paths]
  | cons b w ih =>
    change run (step s b) w ⊆ P at h
    change ∃ v ∈ paths P s n, run s v = run (step s b) w
    by_cases he : s = step s b
    · rw [← he] at h ⊢
      exact ih s h n hn
    have ht := (extendsRun (step s b) w).trans h
    have hg : s ⊂ step s b := ⟨grows s b, fun hr => he (Finset.Subset.antisymm (grows s b) hr)⟩
    have hl := Finset.card_lt_card hg
    have hu := Finset.card_le_card ht
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v, hv, hvw⟩ := ih _ h n (by omega)
      refine ⟨b :: v, ?_, hvw⟩
      rw [paths]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨b, Finset.mem_univ _, ?_⟩
      rw [if_pos ⟨hg, ht⟩]
      exact Finset.mem_image_of_mem _ hv

private theorem bounded {B p : ℕ} (hp : p ∈ pool B) : p ≤ B ∧ Nat.Prime p := by
  simpa [pool, Nat.lt_succ_iff] using hp

private theorem validPlan {B k : ℕ} {a : Plan} (ha : a ∈ candidates B k) :
    feasible B k a := by
  obtain ⟨s, hs, himage⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp himage
  obtain ⟨hs, hk⟩ := Finset.mem_powersetCard.mp hs
  exact ⟨hk, fun _ hp => (bounded (hs hp)).2,
    fun _ hp => (bounded (sound _ _ _ hs w hw hp)).1⟩

private theorem represented {B k : ℕ} (a : Plan) (ha : feasible B k a) :
    ∃ d ∈ candidates B k, yieldCount d = yieldCount a := by
  obtain ⟨hk, hp, hb⟩ := ha
  have h : run a.1 a.2 ⊆ pool B := by
    intro p hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb p hm)),
      primesRun _ _ hp p hm⟩
  obtain ⟨w, hw, he⟩ := covers _ _ _ h ((pool B).card - k) (by omega)
  refine ⟨(a.1, w), Finset.mem_biUnion.mpr ⟨a.1,
    Finset.mem_powersetCard.mpr ⟨(extendsRun _ _).trans h, hk⟩,
    Finset.mem_image_of_mem _ hw⟩, ?_⟩
  simp [yieldCount, he]

theorem OMA.solution : type_of% @OMA.S_mo_78215_c2.main := by
  intro B k
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
    obtain ⟨hs, hk⟩ := Finset.mem_powersetCard.mp hs
    exact hk ▸ Finset.card_le_card hs
  · intro hk
    have hn : ((pool B).powersetCard k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨s, hs⟩ := hn
    have hc : (candidates B k).Nonempty := by
      refine ⟨(s, []), Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩⟩
      apply Finset.mem_image_of_mem
      cases (pool B).card - k <;> simp [paths]
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hc yieldCount
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, he.symm⟩⟩
  · intro a ha
    obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
    refine ⟨validPlan ha, ?_⟩
    intro c hc
    obtain ⟨d, hd, heq⟩ := represented c hc
    rw [← heq, he]
    exact Finset.le_sup (f := yieldCount) hd
