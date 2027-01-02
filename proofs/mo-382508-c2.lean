import OMAStatements.S_mo_382508_c2

namespace OMA.S_mo_382508_c2
variable {n l u d k : ℕ}

private theorem ball_spec (g : Graph n) (d : ℕ) (i j : Fin n) :
    i ∈ ball g j d ↔ ∃ p : (graph g).Walk i j, p.length < d := by
  induction d generalizing i j with
  | zero => simp [ball]
  | succ r ih =>
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨v, hv, he⟩)
      · exact ⟨.nil, Nat.zero_lt_succ _⟩
      · obtain ⟨p, hp⟩ := (ih v j).mp hv
        exact ⟨.cons he p, Nat.succ_lt_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons he p => exact Or.inr ⟨_, (ih _ _).mpr ⟨p, Nat.lt_of_succ_lt_succ hp⟩, he⟩

private theorem test_spec (hn : 0 < n) (g : Graph n) :
    passes l u d g = true ↔ Valid l u d g := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, ball_spec, Valid]
  constructor
  · exact fun h => ⟨h.2.1, fun i j => h.2.2 j i⟩
  · intro h
    obtain ⟨p, hp⟩ := h.2 ⟨0, hn⟩ ⟨0, hn⟩
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hp, h.1, fun j i => h.2 i j⟩

private theorem sound (hn : 0 < n) (t : Fin k → Graph n) (g : Graph n)
    (h : sample l u d k t = some g) : Valid l u d g := by
  induction k with
  | zero => simp [sample] at h
  | succ k ih =>
    rw [sample] at h
    split at h
    · cases h
      exact (test_spec hn _).mp ‹_›
    · exact ih _ h

private theorem swap_sample (hn : 0 < n) (a b : Graph n) (ha : Valid l u d a) (hb : Valid l u d b)
    (t : Fin k → Graph n) :
    sample l u d k (fun i => Equiv.swap a b (t i)) =
      (sample l u d k t).map (Equiv.swap a b) := by
  have same (x : Graph n) : passes l u d (Equiv.swap a b x) = passes l u d x := by
    rw [Equiv.swap_apply_def]
    split
    · subst x
      rw [(test_spec hn _).mpr ha, (test_spec hn _).mpr hb]
    · split
      · subst x
        rw [(test_spec hn _).mpr ha, (test_spec hn _).mpr hb]
      · rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sample, sample, same]
    split
    · rfl
    · exact ih (fun i => t i.succ)

private theorem uniform (hn : 0 < n) (a b : Graph n) (ha : Valid l u d a) (hb : Valid l u d b) :
    count n l u d k (some a) = count n l u d k (some b) := by
  unfold count
  apply Fintype.card_congr
  exact {
    toFun := fun t => ⟨fun i => Equiv.swap a b (t.val i), by
      rw [swap_sample hn a b ha hb, t.property]; simp⟩
    invFun := fun t => ⟨fun i => Equiv.swap a b (t.val i), by
      rw [swap_sample hn a b ha hb, t.property]; simp⟩
    left_inv := fun t => Subtype.ext (funext fun _ => Equiv.swap_apply_self _ _ _)
    right_inv := fun t => Subtype.ext (funext fun _ => Equiv.swap_apply_self _ _ _) }

private theorem exhausted (t : Fin k → Graph n) :
    sample l u d k t = none ↔ ∀ i, passes l u d (t i) = false := by
  induction k with
  | zero => simp [sample]
  | succ k ih =>
    rw [sample, Fin.forall_fin_succ]
    cases h : passes l u d (t 0) <;> simp [ih]

private abbrev Bad (n l u d : ℕ) := {g : Graph n // passes l u d g = false}

private theorem tail_prob :
    failure n l u d k = ((Fintype.card (Bad n l u d) : ℝ) / Fintype.card (Graph n)) ^ k := by
  have h : count n l u d k none = Fintype.card (Fin k → Bad n l u d) := by
    unfold count
    apply Fintype.card_congr
    exact {
      toFun := fun t i => ⟨t.val i, (exhausted _).mp t.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, (exhausted _).mpr fun i => (f i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold failure
  rw [h, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_pow, div_pow]

end OMA.S_mo_382508_c2

open OMA.S_mo_382508_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_382508_c2.main := by
  intro n hn l u d
  refine ⟨fun _ => sound hn, ?_, fun _ => uniform hn, ?_, ?_⟩
  · intro k hk g
    unfold count
    rw [Fintype.card_pos_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact sound hn t g ht
    · intro hg
      cases k with
      | zero => omega
      | succ k => exact ⟨⟨fun _ => g, by simp [sample, (test_spec hn _).mpr hg]⟩⟩
  · intro k
    rw [tail_prob, tail_prob, pow_one]
  · rintro ⟨g, hg⟩
    have lt : Fintype.card (Bad n l u d) < Fintype.card (Graph n) := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      intro surj
      obtain ⟨⟨x, hx⟩, rfl⟩ := surj g
      have h := (test_spec hn _).mpr hg
      change passes l u d x = true at h
      simp [h] at hx
    rw [show failure n l u d = fun k =>
      ((Fintype.card (Bad n l u d) : ℝ) / Fintype.card (Graph n)) ^ k from
        funext fun _ => tail_prob]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · apply (div_lt_one (by positivity)).mpr
      exact_mod_cast lt
