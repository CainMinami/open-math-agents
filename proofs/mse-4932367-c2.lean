import OMAStatements.S_mse_4932367_c2
namespace OMA.S_mse_4932367_c2

variable {n : ℕ}

private theorem later (M : Machine n) {i j : ℕ} (h : i ≤ j)
    (hi : (run M i).1 = none) : run M j = run M i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [run, ih]
    cases hc : run M i with
    | mk q p =>
      rw [hc] at hi
      change q = none at hi
      subst q
      rfl

private theorem finalScore (M : Machine n) (t : ℕ) (ht : (run M t).1 = none) :
    score M = (run M t).2.2.card := by
  classical
  have h : Halts M := ⟨t, ht⟩
  rw [score, dif_pos h, later M (Nat.find_min' h ht) (Nat.find_spec h)]

/- 偶数格保存原纸带，奇数格 2i+1 标记跨过的边 (i,i+1)。
中间状态记住方向和原机下一状态，连停机前的最后一条边也会标记。 -/
private abbrev States (n : ℕ) := Fin n ⊕ (Bool × Option (Fin n))

private noncomputable def code (n : ℕ) : States n ≃ Fin (3*n+2) :=
  Fintype.equivFinOfCardEq (by simp [States]; omega)

private noncomputable def marker (M : Machine n) : Machine (3*n+2) :=
  (code n (.inl M.1), fun q a =>
    match (code n).symm q with
    | .inl i =>
      let (b,d,r) := M.2 i a
      (b,d,some (code n (.inr (d,r))))
    | .inr (d,r) => (true,d,r.map (fun i => code n (.inl i))))

private def pack (s e : Finset ℤ) :=
  s.image (fun i => 2*i) ∪ e.image (fun i => 2*i+1)

private theorem evenSlot (s e : Finset ℤ) (x : ℤ) :
    2*x ∈ pack s e ↔ x ∈ s := by
  simp only [pack, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨i,h,hi⟩ | ⟨i,h,hi⟩)
    · rwa [show x = i by omega]
    · omega
  · exact fun h => .inl ⟨x,h,rfl⟩

private theorem updateSlot (s e : Finset ℤ) (x : ℤ) (b : Bool) :
    writeBit (pack s e) (2*x) b = pack (writeBit s x b) e := by
  ext y
  by_cases h : y = 2*x
  · subst y
    cases b <;> simp [writeBit, evenSlot]
  · have aux (i : ℤ) (hi : 2*i = y) : i ≠ x := by omega
    cases b <;> simp [writeBit, pack, h, Finset.mem_image]
    all_goals grind

private noncomputable def embed (c : Config n) (e : Finset ℤ) : Config (3*n+2) :=
  (c.1.map (fun i => code n (.inl i)), 2*c.2.1, pack c.2.2 e)

private def edges (M : Machine n) : ℕ → Finset ℤ
  | 0 => ∅
  | t+1 => insert (min (run M t).2.1 (run M (t+1)).2.1) (edges M t)

private theorem markSlot (s e : Finset ℤ) (x : ℤ) (d : Bool) :
    (move (move (2*x) d) d, writeBit (pack s e) (move (2*x) d) true) =
    (2 * move x d, pack s (insert (min x (move x d)) e)) := by
  have h : move (2*x) d = 2 * min x (move x d) + 1 := by
    cases d <;> simp [move]; omega
  apply Prod.ext
  · change move (move (2*x) d) d = 2 * move x d
    cases d <;> simp [move] <;> omega
  · simp [writeBit, h, pack, Finset.union_insert]

private theorem doubleStep (M : Machine n) (q : Fin n) (x : ℤ) (s e : Finset ℤ) :
    step (marker M) (step (marker M) (embed (some q,x,s) e)) =
    embed (step M (some q,x,s)) (insert (min x (step M (some q,x,s)).2.1) e) := by
  obtain ⟨b,d,r,hr⟩ : ∃ b d r, M.2 q (decide (x ∈ s)) = (b,d,r) := by
    exact ⟨_,_,_,rfl⟩
  simp [embed, step, marker, evenSlot, hr, updateSlot, markSlot]

private theorem simulated (M : Machine n) (t : ℕ)
    (active : ∀ i < t, (run M i).1 ≠ none) :
    run (marker M) (2*t) = embed (run M t) (edges M t) := by
  induction t with
  | zero => simp [run, marker, embed, edges, pack]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+1+1 by omega, run, run,
      ih (fun i hi => active i (by omega)), edges, run]
    have h := active t (by omega)
    obtain ⟨q,x,s,hc⟩ : ∃ q x s, run M t = (some q,x,s) := by
      rcases hc : run M t with ⟨_|q,x,s⟩
      · simp [hc] at h
      · exact ⟨q,x,s,rfl⟩
    rw [hc]
    exact doubleStep M q x s _

private theorem boundEdges (M : Machine n) (t : ℕ)
    (active : ∀ i < t, (run M i).1 ≠ none) (halt : (run M t).1 = none) :
    (edges M t).card ≤ sigmaBB (3*n+2) := by
  have hs := simulated M t active
  have hm : (run (marker M) (2*t)).1 = none := by simp [hs, embed, halt]
  apply le_trans _ (Finset.le_sup (f := score) (Finset.mem_univ (marker M)))
  rw [finalScore _ _ hm, hs]
  change _ ≤ (pack (run M t).2.2 (edges M t)).card
  have hinj : Function.Injective (fun i : ℤ => 2*i+1) := by
    intro i j h
    dsimp at h
    omega
  exact (Finset.card_image_of_injective _ hinj).symm.le.trans
    (Finset.card_le_card Finset.subset_union_right)

/- 已跨过 m 条不同的边时，读写头和所有非空格都位于 [-m,m]。
边的左端点严格小于 m，因此再次跨过旧边不会越界。 -/
private def fits (x : ℤ) (s e : Finset ℤ) : Prop :=
  (-(e.card : ℤ) ≤ x ∧ x ≤ e.card) ∧
  (∀ i ∈ s, -(e.card : ℤ) ≤ i ∧ i ≤ e.card) ∧
  (∀ i ∈ e, -(e.card : ℤ) ≤ i ∧ i < e.card)

private theorem fitsNext (x : ℤ) (s e : Finset ℤ) (b d : Bool) (h : fits x s e) :
    fits (move x d) (writeBit s x b) (insert (min x (move x d)) e) := by
  obtain ⟨hx,hs,he⟩ := h
  have hm : move x d = x+1 ∨ move x d = x-1 := by cases d <;> simp [move]
  have hc := Finset.card_le_card (Finset.subset_insert (min x (move x d)) e)
  have edge : -((insert (min x (move x d)) e).card : ℤ) ≤ min x (move x d) ∧
      min x (move x d) < ((insert (min x (move x d)) e).card : ℤ) := by
    by_cases hi : min x (move x d) ∈ e
    · have := he _ hi
      omega
    · rw [Finset.card_insert_of_notMem hi]
      omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have hor : i = x ∨ i ∈ s := by
      cases b <;> simp [writeBit] at hi <;> tauto
    rcases hor with rfl | hi'
    · omega
    · have := hs _ hi'
      omega
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact edge
    · have := he _ hi'
      omega

private theorem space (M : Machine n) (t : ℕ)
    (active : ∀ i < t, (run M i).1 ≠ none) :
    fits (run M t).2.1 (run M t).2.2 (edges M t) := by
  induction t with
  | zero => simp [fits, edges, run]
  | succ t ih =>
    have prev := ih (fun i hi => active i (by omega))
    have h := active t (by omega)
    rw [edges, run]
    rcases hc : run M t with ⟨_|q,x,s⟩
    · simp [hc] at h
    · rw [hc] at prev
      exact fitsNext x s _ (M.2 q (decide (x ∈ s))).1 (M.2 q (decide (x ∈ s))).2.1 prev

private theorem shiftRun (M : Machine n) {i j : ℕ} (h : run M i = run M j) (k : ℕ) :
    run M (i+k) = run M (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, run, run, ih]

/- 首次停机前若有两个时刻配置相同，就能把停机时刻提前。 -/
private theorem timeBound (M : Machine n) (t : ℕ)
    (active : ∀ i < t, (run M i).1 ≠ none) (halt : (run M t).1 = none) :
    t ≤ limit n (sigmaBB (3*n+2)) := by
  let k := sigmaBB (3*n+2)
  let I := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let C : Finset (Config n) := Finset.univ ×ˢ (I ×ˢ I.powerset)
  have count : C.card = limit n k := by
    have size : I.card = 2*k+1 := by
      rw [show I = Finset.Icc (-(k : ℤ)) (k : ℤ) from rfl, Int.card_Icc]
      omega
    simp only [C, Finset.card_product, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, Finset.card_powerset, size, limit]
  have distinct (i j : ℕ) (hij : i < j) (hj : j < t) (eq : run M i = run M j) : False := by
    have he := shiftRun M eq (t-j)
    rw [show j + (t-j) = t by omega] at he
    exact active (i+(t-j)) (by omega) (by rw [he, halt])
  have mono : Monotone (edges M) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [edges]
    exact Finset.subset_insert _ _
  rw [← count, ← Finset.card_range t]
  apply Finset.card_le_card_of_injOn (run M)
  · intro i hi
    have hit := Finset.mem_range.mp hi
    have hk : (edges M i).card ≤ k :=
      (Finset.card_le_card (mono hit.le)).trans (boundEdges M t active halt)
    obtain ⟨hx,hs,_⟩ := space M i (fun j hj => active j (by omega))
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_powerset.mpr (by
        intro j hj
        have := hs _ hj
        exact Finset.mem_Icc.mpr (by omega))⟩⟩
  · intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (distinct j i h (Finset.mem_range.mp hi) eq.symm).elim

private theorem decideHalt (M : Machine n) :
    Halts M ↔ (simulate M (sigmaBB (3*n+2))).1 = none := by
  classical
  constructor
  · intro h
    have ht := Nat.find_spec h
    have bound := timeBound M (Nat.find h) (fun _ hi => Nat.find_min h hi) ht
    rw [simulate, later M bound ht]
    exact ht
  · exact fun h => ⟨_,h⟩

end OMA.S_mse_4932367_c2

open OMA.S_mse_4932367_c2

theorem OMA.solution : type_of% @OMA.S_mse_4932367_c2.main := by
  intro oracle ho n
  rw [ho, ho]
  refine ⟨decideHalt, ?_⟩
  unfold sigmaBB checkValue
  apply Finset.sup_congr rfl
  intro M _
  change score M = if (simulate M (sigmaBB (3*n+2))).1 = none then
    (simulate M (sigmaBB (3*n+2))).2.2.card else 0
  split
  · next h => exact finalScore M _ h
  · next h => exact dif_neg (mt (decideHalt M).mp h)
