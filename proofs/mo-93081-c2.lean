import OMAStatements.S_mo_93081_c2

open OMA.S_mo_93081_c2

private theorem subRef {q p : Condition} (h : q.val ⊆ p.val) : Refines q p :=
  ⟨0, fun _ _ hi => h hi⟩

-- Remove the finite exceptions at each stage so the fusion sequence is nested.
private theorem stepDecision (t : FunctionName) (n : ℕ) (p : Condition) :
    ∃ q : Condition, q.val ⊆ p.val ∧ ∃ k, t.forces q n k := by
  obtain ⟨r, ⟨b, hb⟩, k, hk⟩ := t.decide n p
  have hi : (r.val ∩ p.val).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨i, h, hgt⟩ := r.property.exists_gt (max a b)
    exact ⟨i, ⟨h, hb i (by omega) h⟩, by omega⟩
  exact ⟨⟨_, hi⟩, Set.inter_subset_right, k, t.persistent (subRef Set.inter_subset_left) hk⟩

private theorem fusion (t : FunctionName) (p : Condition) :
    ∃ q : Condition, Refines q p ∧ ∃ f : ℕ → ℕ, ∀ n, t.forces q n (f n) := by
  choose nextP hsub hdec using stepDecision t
  let s : ℕ → Condition := Nat.rec p nextP
  have nest : Antitone (fun n => (s n).val) :=
    antitone_nat_of_succ_le (fun n => hsub n (s n))
  choose x hx hgt using fun n => (s n).property.exists_gt n
  let q : Condition := ⟨Set.range x,
    Set.infinite_of_forall_exists_gt (fun n => ⟨x n, Set.mem_range_self n, hgt n⟩)⟩
  have lower (n : ℕ) : Refines q (s n) := by
    obtain ⟨b, hb⟩ := ((Set.finite_Iic n).image x).bddAbove
    refine ⟨b + 1, ?_⟩
    rintro _ hi ⟨m, rfl⟩
    have hnm : n ≤ m := by
      by_contra! h
      have := hb (show x m ∈ x '' Set.Iic n from ⟨m, h.le, rfl⟩)
      omega
    exact nest hnm (hx m)
  choose f hf using fun n => hdec n (s n)
  exact ⟨q, lower 0, f, fun n => t.persistent (lower (n + 1)) (hf n)⟩

-- If no fibre is infinite, the successive record highs form an infinite set.
private theorem thinSet (f : ℕ → ℕ) (p : Condition) :
    ∃ q : Condition, q.val ⊆ p.val ∧ Homogeneous f q.val := by
  classical
  by_cases h : ∃ c, {i ∈ p.val | f i = c}.Infinite
  · obtain ⟨c, hc⟩ := h
    exact ⟨⟨_, hc⟩, fun _ hi => hi.1, Or.inl ⟨c, fun _ hi => hi.2⟩⟩
  let B := {j ∈ p.val | ∀ i ∈ p.val, i < j → f i < f j}
  have inf : B.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨b, hb⟩ := ((Set.finite_Iic a).image f).bddAbove
    have ex : ∃ j ∈ p.val, b < f j := by
      by_contra! he
      apply p.property
      apply ((Set.finite_Iic b).biUnion (t := fun c => {i ∈ p.val | f i = c})
        (fun c _ => Set.not_infinite.mp (fun hc => h ⟨c, hc⟩))).subset
      intro i hi
      exact Set.mem_biUnion (he i hi) ⟨hi, rfl⟩
    obtain ⟨hj, hjb⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex, ⟨hj, ?_⟩, ?_⟩
    · intro i hi hij
      by_contra! hle
      exact hij.not_ge (Nat.find_min' ex ⟨hi, hjb.trans_le hle⟩)
    · by_contra! hle
      exact hjb.not_ge (hb ⟨_, hle, rfl⟩)
  exact ⟨⟨B, inf⟩, fun _ hi => hi.1, Or.inr (fun _ hi _ hj hij => hj.2 _ hi.1 hij)⟩

private theorem denseNames (t : FunctionName) : DenseBelowAll (Witnesses t) := by
  intro p
  obtain ⟨r, ⟨b, hb⟩, f, hf⟩ := fusion t p
  obtain ⟨q, hq, good⟩ := thinSet f r
  exact ⟨q, ⟨b, fun i hi h => hb i hi (hq h)⟩, f,
    fun n => t.persistent (subRef hq) (hf n), good⟩

theorem OMA.solution : type_of% @OMA.S_mo_93081_c2.main := by
  refine ⟨denseNames, Witnesses, denseNames, ?_⟩
  intro M U free meets
  have readName (t : FunctionName) (ht : t ∈ M) (f : ℕ → ℕ) (hf : Interprets U t f) :
      ∃ q : Condition, q.val ∈ U ∧ (∀ n, t.forces q n (f n)) ∧ Homogeneous f q.val := by
    obtain ⟨q, ⟨g, hg, good⟩, hq⟩ := meets t ht
    have eq : f = g := by
      funext n
      obtain ⟨r, hr, hd⟩ := hf n
      let s : Condition := ⟨r.val ∩ q.val, free _ (Filter.inter_mem hr hq)⟩
      exact t.unique (p := s) (t.persistent (subRef Set.inter_subset_left) hd)
        (t.persistent (subRef Set.inter_subset_right) (hg n))
    subst f
    exact ⟨q, hq, hg, good⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, ⟨f, hf, _⟩, hq⟩ := meets t ht
    exact ⟨f, fun n => ⟨q, hq, hf n⟩⟩
  · intro t ht f hf
    obtain ⟨q, hq, hd, _⟩ := readName t ht f hf
    exact ⟨q, hq, hd⟩
  · rintro f ⟨t, ht, hf⟩
    obtain ⟨q, hq, _, good⟩ := readName t ht f hf
    exact ⟨q.val, hq, good⟩
