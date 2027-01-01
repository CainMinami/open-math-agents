import OMAStatements.S_mo_287620_c2

namespace OMA.S_mo_287620_c2
variable {V R : Type} [DecidableEq V] [AddMonoid R] [LinearOrder R] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H C : Finset V} {p q : ℕ} {d : V → V → R}

private theorem mem_blocks {r : ℕ} {b : List V} :
    b ∈ blocks H r ↔ b.length = r ∧ ∀ z ∈ b, z ∈ H := by
  induction r generalizing b with
  | zero => cases b <;> simp [blocks]
  | succ r ih =>
    cases b with
    | nil => simp [blocks]
    | cons u t => simp [blocks, ih, and_comm, and_left_comm, and_assoc]

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem split_chain (x y : V) (b w : List V) :
    (x :: (b ++ y :: w)).IsChain G.Adj ↔
      (x :: (b ++ [y])).IsChain G.Adj ∧ (y :: w).IsChain G.Adj := by
  induction b generalizing x with
  | nil => simp
  | cons z b ih => simp only [List.cons_append, List.isChain_cons_cons, ih, and_assoc]

omit [DecidableEq V] [LinearOrder R] in
private theorem split_cost (x y : V) (b w : List V) :
    cost d x (b ++ y :: w) = cost d x (b ++ [y]) + cost d y w := by
  induction b generalizing x with
  | nil => simp [cost]
  | cons z b ih => simp only [List.cons_append, cost, ih, add_assoc]

private theorem peel {x : V} {cs : List V} :
    (x :: cs).Nodup ∧ (x :: cs).toFinset = C ↔
      x ∈ C ∧ cs.Nodup ∧ cs.toFinset = C.erase x := by
  rw [List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl⟩
    exact ⟨Finset.mem_insert_self .., hn, (Finset.erase_insert (by simpa using hx)).symm⟩
  · rintro ⟨hx, hn, he⟩
    refine ⟨⟨?_, hn⟩, by rw [he, Finset.insert_erase hx]⟩
    simpa only [List.mem_toFinset] using (show x ∉ cs.toFinset by rw [he]; simp)

private theorem mem_dp {n k : ℕ} {x : V} {S : Finset V} {a : R}
    (hs : S.card = n) :
    a ∈ dp G H p q d n k x S ↔
      ∃ cs w : List V, cs.Nodup ∧ cs.toFinset = S ∧ Pattern H p q k x cs w ∧
        (x :: w).IsChain G.Adj ∧ cost d x w = a := by
  induction n generalizing k x S a with
  | zero =>
    have hS := Finset.card_eq_zero.mp hs
    subst S
    constructor
    · intro ha
      have : a = 0 := by simpa [dp] using ha
      exact ⟨[], [], by simp, by simp, .stop .., by simp, this.symm⟩
    · rintro ⟨cs, w, _, he, hp, _, rfl⟩
      have : cs = [] := by simpa using he
      subst cs
      cases hp
      simp [dp, cost]
  | succ n ih =>
    have smaller (y : V) (hy : y ∈ S) : (S.erase y).card = n := by
      rw [Finset.card_erase_of_mem hy, hs, Nat.succ_sub_one]
    rw [dp]
    constructor
    · intro ha
      obtain ⟨y, hy, ht⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨v, hsub, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hb, hd, hadj⟩ := Finset.mem_filter.mp hb
      obtain ⟨hl, hh⟩ := mem_blocks.mp hb
      obtain ⟨cs, w, hn, he, hp, hw, rfl⟩ := (ih (smaller y hy)).mp hsub
      obtain ⟨hn', he'⟩ := peel.mpr ⟨hy, hn, he⟩
      exact ⟨y :: cs, b ++ y :: w, hn', he', .next b hl hh hd hp,
        (split_chain ..).mpr ⟨hadj, hw⟩, split_cost ..⟩
    · rintro ⟨cs, w, hn, he, hp, hw, rfl⟩
      cases hp with
      | stop =>
        subst S
        simp at hs
      | @next _ _ y cs w b hl hh hd ht =>
        obtain ⟨hy, hn', he'⟩ := peel.mp ⟨hn, he⟩
        obtain ⟨hadj, hw'⟩ := (split_chain ..).mp hw
        refine Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_biUnion.mpr
          ⟨cost d x (b ++ [y]), Finset.mem_image.mpr ⟨b, ?_, rfl⟩, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨mem_blocks.mpr ⟨hl, hh⟩, hd, hadj⟩
        · exact Finset.mem_image.mpr ⟨cost d y w,
            (ih (smaller y hy)).mpr ⟨cs, w, hn', he', ht, hw', rfl⟩,
            (split_cost ..).symm⟩

private theorem mem_prices {a : R} :
    a ∈ prices G H p q d C ↔ ∃ x w, Route G C H p q x w ∧ cost d x w = a := by
  unfold prices
  constructor
  · intro ha
    split at ha
    next hc =>
      obtain ⟨x, hx, ht⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨cs, w, hn, he, hp, hw, hv⟩ := (mem_dp rfl).mp ht
      obtain ⟨hn', he'⟩ := peel.mpr ⟨hx, hn, he⟩
      refine ⟨x, w, ⟨cs, ?_, hn', he', hp, hw⟩, hv⟩
      intro h
      subst cs
      rw [← he'] at hc
      simp at hc
    next => simp at ha
  · rintro ⟨x, w, ⟨cs, hne, hn, he, hp, hw⟩, rfl⟩
    have hc : 2 ≤ C.card := by
      rw [← he, List.toFinset_card_of_nodup hn, List.length_cons]
      have := List.length_pos_iff.mpr hne
      omega
    rw [if_pos hc]
    obtain ⟨hx, hn', he'⟩ := peel.mp ⟨hn, he⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, (mem_dp rfl).mpr ⟨cs, w, hn', he', hp, hw, rfl⟩⟩

end OMA.S_mo_287620_c2

open OMA.S_mo_287620_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_287620_c2.main := by
  intro V R _ _ _ _ G _ C H p q d _ _ _ _
  refine ⟨⟨?_, ?_⟩, fun _ => mem_prices, fun h => ⟨?_, ?_⟩⟩
  · rintro ⟨x, w, hr⟩
    exact ⟨cost d x w, mem_prices.mpr ⟨x, w, hr, rfl⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨x, w, hr, _⟩ := mem_prices.mp ha
    exact ⟨x, w, hr⟩
  · exact mem_prices.mp (Finset.min'_mem _ h)
  · intro a ha
    exact Finset.min'_le _ _ (mem_prices.mpr ha)
