import OMAStatements.S_mo_350082_c2

open OMA.S_mo_350082_c2

namespace CycleDP

theorem compress {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    compact f xs ⊆ xs ∧ ((compact f xs).map f).Nodup ∧
    ∀ a ∈ xs, f a ∈ (compact f xs).map f := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    rw [compact]
    split
    · rename_i h
      refine ⟨fun _ ha => List.mem_cons_of_mem _ (ih.1 ha), ih.2.1, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact ih.2.2 a ha
    · rename_i h
      refine ⟨?_, by rw [List.map_cons, List.nodup_cons]; exact ⟨h, ih.2.1⟩, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.1 ha)
      · intro a ha
        rw [List.map_cons]
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2.2 a ha)

variable {n : ℕ} {W : Type} [AddCommMonoid W] [LinearOrder W]
  {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → W} {s : Fin n} {t : W}
  [DecidableRel G.Adj]

theorem valid {k : ℕ} {l : List (Fin n)} (h : l ∈ layer G w s t k) :
    l.length = k ∧ (l ++ [s]).Nodup ∧ linked G s l ∧ (l = [] ∨ cost w s l ≤ t) := by
  induction k generalizing l with
  | zero =>
    simp only [layer, List.mem_singleton] at h
    subst l
    simp [linked]
  | succ k ih =>
    rw [layer] at h
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp ((compress _ _).1 h)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hn, he, hc⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
    obtain ⟨hlen, hd, hl, _⟩ := ih hr
    rw [List.length_cons, List.cons_append, List.nodup_cons, linked]
    exact ⟨congrArg Nat.succ hlen, ⟨hn, hd⟩, ⟨he, hl⟩, Or.inr hc⟩

variable [IsOrderedAddMonoid W]
  (hw : ∀ u v, G.Adj u v → 0 ≤ w u v)

include hw in
theorem representative (l : List (Fin n)) (hd : (l ++ [s]).Nodup)
    (hl : linked G s l) (hc : cost w s l ≤ t) :
    ∃ r ∈ layer G w s t l.length, key w s r = key w s l := by
  induction l with
  | nil => exact ⟨[], by simp [layer], rfl⟩
  | cons v l ih =>
    rw [List.cons_append, List.nodup_cons] at hd
    rw [linked] at hl
    rw [cost] at hc
    obtain ⟨r, hr, heq⟩ := ih hd.2 hl.2 ((le_add_of_nonneg_left (hw _ _ hl.1)).trans hc)
    simp only [key, Prod.mk.injEq] at heq
    obtain ⟨hs, hf, hwgt⟩ := heq
    have ha : allowed G w s t v r := by
      unfold allowed
      rw [cost, hf, hwgt]
      refine ⟨?_, hl.1, hc⟩
      have hm : v ∈ r ↔ v ∈ l := by
        simpa using (show v ∈ r.toFinset ↔ v ∈ l.toFinset by rw [hs])
      simpa only [List.mem_append, hm] using hd.1
    rw [List.length_cons, layer]
    apply List.mem_map.mp
    have eq : key w s (v :: r) = key w s (v :: l) := by
      simp only [key, List.toFinset_cons, hs, cost, hf, hwgt]
      rfl
    rw [← eq]
    apply (compress _ _).2.2
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
      ⟨v, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ha⟩, rfl⟩⟩

include hw in
omit [DecidableRel G.Adj] in
theorem nonneg {l : List (Fin n)} (h : linked G s l) : 0 ≤ cost w s l := by
  induction l with
  | nil => simp [cost]
  | cons v l ih =>
    rw [linked] at h
    rw [cost]
    exact add_nonneg (hw _ _ h.1) (ih h.2)

include hw in
theorem bound (B : Finset W) (hB : ∀ l, (l ++ [s]).Nodup → linked G s l →
        0 ≤ cost w s l → cost w s l ≤ t → cost w s l ∈ B) (k : ℕ) :
    (layer G w s t k).length ≤ 2^n * (n * (B.card + 1)) := by
  let ks := (layer G w s t k).map (key w s)
  have nd : ks.Nodup := by
    unfold ks
    cases k with
    | zero => simp [layer]
    | succ k => rw [layer]; exact (compress _ _).2.1
  have sub : ks.toFinset ⊆ (Finset.univ : Finset (Fin n)).powerset ×ˢ
      ((Finset.univ : Finset (Fin n)) ×ˢ insert 0 B) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change cost w s l ∈ insert 0 B
    obtain ⟨_, hd, he, hc⟩ := valid hl
    rcases hc with rfl | hc
    · simp [cost]
    · exact Finset.mem_insert_of_mem (hB l hd he (nonneg hw he) hc)
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, Finset.card_product, Finset.card_product,
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at h
  unfold ks at h
  rw [List.length_map] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)))

end CycleDP

open CycleDP

theorem OMA.solution : type_of% @OMA.S_mo_350082_c2.main := by
  intro W _ _ _ n G _ w s t hw
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hl
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hm
    obtain ⟨_, hd, he, _⟩ := valid hk
    obtain ⟨hlen, ha, hc⟩ := of_decide_eq_true hp
    exact ⟨hlen, hd, by rw [linked]; exact ⟨ha, he⟩, hc⟩
  · rintro l ⟨hlen, hd, he, hc⟩
    rw [linked] at he
    rw [cost] at hc
    have ht : cost w s l ≤ t := hc ▸ le_add_of_nonneg_left (hw _ _ he.1)
    obtain ⟨r, hr, eq⟩ := representative hw l hd he.2 ht
    refine ⟨r, ?_, eq⟩
    have hn := hd.length_le_card
    simp only [List.length_append, List.length_singleton, Fintype.card_fin] at hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr hn, hr⟩, ?_⟩
    apply decide_eq_true
    simp only [key, Prod.mk.injEq] at eq
    rw [(valid hr).1, cost, eq.2.1, eq.2.2]
    exact ⟨hlen, he.1, hc⟩
  · intro B hB
    have hb := bound (s := s) hw B hB
    refine ⟨hb, ?_⟩
    unfold attempts
    let M := 2^n * (n * (B.card + 1)) * n
    calc
      _ ≤ ∑ _j ∈ Finset.range n, n * M := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ _k ∈ Finset.range j, M :=
            Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hb k)
          _ = j * M := by simp
          _ ≤ n * M := Nat.mul_le_mul_right _ (Finset.mem_range.mp hj).le
      _ = _ := by simp [M]
