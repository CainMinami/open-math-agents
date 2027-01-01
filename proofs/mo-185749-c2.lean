import OMAStatements.S_mo_185749_c2

open Finset OMA.S_mo_185749_c2

namespace ClusterCount
open scoped Classical
variable {n k : ℕ}

-- A restriction to T has only 2^k possible values.
private theorem source_mem (g h : Vertex n) (hh : h ∈ operators n k) :
    h ∘ g ∈ core n k := by
  classical
  obtain ⟨T, hT, dep⟩ := (mem_filter.mp hh).2
  let extend : (↥T → Bool) → Cube n := fun z j => if hj : j ∈ T then z ⟨j, hj⟩ else false
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have sub : univ.image (h ∘ g) ⊆ univ.image (h ∘ extend) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun j => g x j.val, mem_univ _, dep _ _ ?_⟩
    intro j hj
    simp [extend, hj]
  exact (card_le_card sub).trans (card_image_le.trans (by
    simp [hT]))

private theorem split_count {α : Type} [Fintype α] [DecidableEq α]
    (u : Finset α) (F : Finset α → ℕ) :
    ∑ s ∈ univ.powerset, F s =
      ∑ c ∈ u.powerset, ∑ t ∈ uᶜ.powerset, F (c ∪ t) := by
  rw [← sum_product']
  refine sum_bij' (fun s _ => (s ∩ u, s ∩ uᶜ)) (fun p _ => p.1 ∪ p.2)
    (fun s _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩) (fun p _ => mem_powerset.mpr (subset_univ _))
    ?_ ?_ ?_
  · intro s _
    ext x
    by_cases hx : x ∈ u <;> simp [hx]
  · rintro ⟨c,t⟩ hp
    obtain ⟨hc,ht⟩ := mem_product.mp hp
    have hc' : c ⊆ u := mem_powerset.mp hc
    have ht' : t ⊆ uᶜ := mem_powerset.mp ht
    apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union, mem_compl]
    · have := fun h : x ∈ t => mem_compl.mp (ht' h)
      exact ⟨fun h => h.1.resolve_right (fun ht => this ht h.2), fun h => ⟨.inl h, hc' h⟩⟩
    · exact ⟨fun h => h.1.resolve_left (fun hc => h.2 (hc' hc)),
        fun h => ⟨.inr h, mem_compl.mp (ht' h)⟩⟩
  · intro s _
    congr 1
    ext x
    by_cases hx : x ∈ u <;> simp [hx]

private theorem expand_tally (a : ℕ) (b : ℝ) (c : Finset (Vertex n))
    (l : List (Vertex n)) (hl : l.Nodup) (r i d : ℕ) :
    tally a b k c l r i d =
      ∑ t ∈ l.toFinset.powerset, tally a b k c [] (r + t.card)
        (i + ∑ g ∈ t, hits k c g)
        (d + ∑ g ∈ t, ((operators n k).card - hits k c g)) := by
  classical
  induction l generalizing r i d with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hg,hn⟩ := List.nodup_cons.mp hl
    have h : g ∉ gs.toFinset := by simpa using hg
    rw [tally, List.toFinset_cons, sum_powerset_insert h, ih hn, ih hn]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    have hgt : g ∉ t := fun hm => h (mem_powerset.mp ht hm)
    rw [card_insert_of_notMem hgt, sum_insert hgt, sum_insert hgt,
      Nat.add_comm t.card 1, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]

private theorem score (a : ℕ) (b : ℝ) (s c : Finset (Vertex n))
    (hs : ∀ f ∈ core n k, f ∈ s ↔ f ∈ c) :
    (if s.card = a ∧ clustered k b s then 1 else 0 : ℕ) =
      tally a b k c [] s.card (∑ g ∈ s, hits k c g)
        ((∑ g, hits k c g) + ∑ g ∈ s, ((operators n k).card - hits k c g)) := by
  classical
  have hi : (((univ : Finset (Vertex n)) ×ˢ operators n k).filter
      fun e => e.2 ∘ e.1 ∈ s ∧ e.1 ∈ s).card = ∑ g ∈ s, hits k c g := by
    rw [card_filter, sum_product]
    conv_rhs => rw [← univ_inter s, ← sum_ite_mem]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ s
    · rw [if_pos hg, hits, card_filter]
      exact sum_congr rfl fun h hh => by simp [hg, hs _ (source_mem g h hh)]
    · simp [hg]
  have hd : (((univ : Finset (Vertex n)) ×ˢ operators n k).filter
      fun e => e.2 ∘ e.1 ∈ s ∨ e.1 ∈ s).card =
      (∑ g, hits k c g) + ∑ g ∈ s, ((operators n k).card - hits k c g) := by
    rw [card_filter, sum_product]
    conv_rhs => rhs; rw [← univ_inter s, ← sum_ite_mem]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ s
    · have le : hits k c g ≤ (operators n k).card := card_filter_le _ _
      simp [hg, Nat.add_sub_of_le le]
    · rw [if_neg hg, add_zero, hits, card_filter]
      exact sum_congr rfl fun h hh => by simp [hg, hs _ (source_mem g h hh)]
  simp only [clustered, hi, hd, tally]

end ClusterCount

open ClusterCount
theorem OMA.solution : type_of% @OMA.S_mo_185749_c2.main := by
  classical
  intro n k a b
  rw [powersetCard_eq_filter, filter_filter, card_filter, split_count (core n k)]
  refine sum_congr rfl fun c hc => ?_
  rw [expand_tally _ _ _ _ (nodup_toList _), toList_toFinset]
  refine sum_congr rfl fun t ht => ?_
  have hc' := mem_powerset.mp hc
  have ht' := mem_powerset.mp ht
  have dis : Disjoint c t := disjoint_left.mpr fun _ h h' => mem_compl.mp (ht' h') (hc' h)
  have hs : ∀ f ∈ core n k, f ∈ c ∪ t ↔ f ∈ c := by
    intro f hf
    have hft : f ∉ t := fun h => mem_compl.mp (ht' h) hf
    simp [hft]
  rw [score a b _ c hs, card_union_of_disjoint dis, sum_union dis, sum_union dis,
    Nat.add_assoc]
