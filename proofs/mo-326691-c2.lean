import OMAStatements.S_mo_326691_c2

open Finset OMA.S_mo_326691_c2
open scoped Classical

private def used {n k : ℕ} (s : Fin n → Fin (k+1)) :=
  (univ.image s).erase (Fin.last k)

private lemma relabel {n q l : ℕ} (e : Fin q ↪o Fin l) (p : Fin n → Fin q) :
    minimalRotation (e ∘ p) ↔ minimalRotation p := by
  simp only [minimalRotation, Function.comp_apply, e.injective.eq_iff, e.le_iff_le]

private lemma fiber {n k m : ℕ} (j : Fin n) (A : Finset (Fin (k+1)))
    (ha : Fin.last k ∉ A) (hm : #A = m) :
    #{s : Fin n → Fin (k+1) | minimalRotation s ∧ s j = Fin.last k ∧ used s = A}
      = coefficient n m j := by
  let B := insert (Fin.last k) A
  have hb : #B = m+1 := by simp [B, ha, hm]
  let e := B.orderEmbOfFin hb
  have hr : ∀ x, x ∈ B ↔ ∃ y, e y = x := by
    intro x
    change x ∈ (B : Set _) ↔ x ∈ Set.range e
    rw [show Set.range e = ↑B from B.range_orderEmbOfFin hb]
  have ht : e (Fin.last m) = Fin.last k := by
    obtain ⟨y, hy⟩ := (hr (Fin.last k)).mp (by simp [B])
    apply le_antisymm (Fin.le_last _)
    exact hy ▸ e.monotone (Fin.le_last y)
  unfold coefficient
  rw [← card_filter]
  symm
  apply card_bij (fun p _ => e ∘ p)
  · intro p hp
    obtain ⟨_, hs, hj, hmin⟩ := mem_filter.mp hp
    have hi : univ.image (e ∘ p) = B := by
      ext x
      rw [mem_image, hr]
      constructor
      · rintro ⟨i, _, rfl⟩
        exact ⟨p i, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨i, rfl⟩ := hs y
        exact ⟨i, mem_univ _, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (relabel e p).mpr hmin,
      by simp [hj, ht], by unfold used; rw [hi]; simp [B, ha]⟩
  · intro p _ q _ h
    exact funext fun i => e.injective (congrFun h i)
  · intro s hs
    obtain ⟨_, hmin, hj, hu⟩ := mem_filter.mp hs
    have hi : univ.image s = B := by
      unfold B
      rw [← hu, used, insert_erase (mem_image.mpr ⟨j, mem_univ _, hj⟩)]
    have hex : ∀ i, ∃ y, e y = s i := fun i =>
      (hr _).mp (hi ▸ mem_image_of_mem s (mem_univ i))
    choose p hp using hex
    have he : e ∘ p = s := funext hp
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, ?_, ?_, (relabel e p).mp (he.symm ▸ hmin)⟩, he⟩
    · intro y
      have hy : e y ∈ univ.image s := by rw [hi]; exact (hr _).mpr ⟨y, rfl⟩
      obtain ⟨i, _, h⟩ := mem_image.mp hy
      exact ⟨i, e.injective ((hp i).trans h)⟩
    · exact e.injective ((hp j).trans (hj.trans ht.symm))

theorem OMA.solution : type_of% @OMA.S_mo_326691_c2.main := by
  intro n k j
  let W := univ.filter (fun s : Fin n → Fin (k+1) => minimalRotation s ∧ s j = Fin.last k)
  let L := (univ : Finset (Fin (k+1))).erase (Fin.last k)
  have bound : Set.MapsTo (fun s : Fin n → Fin (k+1) => #(used s)) ↑W ↑(range n) := by
    intro s hs
    have hj := (mem_filter.mp hs).2.2
    have h : Fin.last k ∈ univ.image s := mem_image.mpr ⟨j, mem_univ _, hj⟩
    have hc : #(univ.image s) ≤ n := by simpa using (card_image_le (s := univ) (f := s))
    exact mem_range.mpr (lt_of_lt_of_le (card_erase_lt_of_mem h) hc)
  change #W = _
  rw [card_eq_sum_card_fiberwise bound]
  apply sum_congr rfl
  intro m _
  have sub : Set.MapsTo (@used n k) ↑(W.filter fun s => #(used s) = m) ↑(powersetCard m L) := by
    intro s hs
    refine mem_powersetCard.mpr ⟨?_, (mem_filter.mp hs).2⟩
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  rw [card_eq_sum_card_fiberwise sub]
  have hl : #L = k := by simp [L, card_erase_of_mem]
  calc
    _ = ∑ _A ∈ powersetCard m L, coefficient n m j := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨hsub, hm⟩ := mem_powersetCard.mp hA
      have ha : Fin.last k ∉ A := fun h => notMem_erase _ _ (hsub h)
      rw [← fiber j A ha hm]
      apply congrArg Finset.card
      ext s
      simp only [W, mem_filter, mem_univ, true_and]
      constructor
      · exact fun ⟨⟨⟨a,b⟩,_⟩,c⟩ => ⟨a,b,c⟩
      · exact fun ⟨a,b,c⟩ => ⟨⟨⟨a,b⟩, by rw [c, hm]⟩,c⟩
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, hl]
