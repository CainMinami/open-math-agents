import OMAStatements.S_oeis_a367118

open Finset OMA.S_oeis_a367118
namespace OMA.P_oeis_a367118

lemma point_card (n : ℕ) : Fintype.card (Point n) = 3*n+3 := by
  simp [Point]; omega

lemma side_card (n : ℕ) (i : Fin 3) : (side n i).card = n+2 := by
  simp [side]; omega

lemma side_inter_card (n : ℕ) (i j : Fin 3) (h : i ≠ j) :
    (side n i ∩ side n j).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (p | p) hp (q | q) hq <;> simp [side] at hp hq
  · have corner : ∀ i j p q : Fin 3, i ≠ j → p ≠ i → p ≠ j → q ≠ i → q ≠ j → p = q := by decide
    exact congrArg Sum.inl (corner i j p q h hp.1 hp.2 hq.1 hq.2)
  all_goals grind

lemma card_split {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (k l : ℕ) :
    ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      s.card.choose k * (Fintype.card α - s.card).choose l := by
  classical
  have h : ((univ.powersetCard (k+l)).filter fun q => (q ∩ s).card = k).card =
      (s.powersetCard k ×ˢ (univ \ s).powersetCard l).card := by
    apply card_nbij' (fun q => (q ∩ s,q \ s)) fun p => p.2 ∪ p.1
    · intro q hq
      have := card_inter_add_card_sdiff q s
      simp [mem_powersetCard] at hq ⊢
      grind
    · rintro ⟨x,y⟩ h
      simp [mem_powersetCard] at h ⊢
      have hd : Disjoint y x := disjoint_left.mpr (by grind)
      rw [card_union_of_disjoint hd,show (y ∪ x) ∩ s = x by ext;grind]
      omega
    · intro q _; exact sdiff_union_inter _ _
    · rintro ⟨x,y⟩ h
      simp [mem_powersetCard] at h
      apply Prod.ext <;> ext <;> simp <;> grind
  rw [h, card_product, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (subset_univ _), card_univ]

lemma bad_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ((univ.powersetCard 4).filter fun q => 2 < (q ∩ s).card).card =
      s.card.choose 4 + s.card.choose 3 * (Fintype.card α - s.card) := by
  classical
  have he : (univ.powersetCard 4).filter (fun q => 2 < (q ∩ s).card) =
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 3) ∪
      ((univ.powersetCard 4).filter fun q => (q ∩ s).card = 4) := by
    ext q
    simp only [mem_filter, mem_union]
    have := card_le_card (inter_subset_left : q ∩ s ⊆ q)
    simp [mem_powersetCard]
    omega
  rw [he, card_union_of_disjoint]
  · simpa [add_comm] using congrArg₂ (· + ·) (card_split s 3 1) (card_split s 4 0)
  · exact disjoint_left.mpr fun q h3 h4 => by grind

lemma chords_count (n : ℕ) :
    (chords n).card + 3 * (n+2).choose 2 = (3*n+3).choose 2 := by
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun i => (side n i).powersetCard 2) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro c h g
    obtain ⟨h,e⟩ := mem_powersetCard.mp h
    have := (card_le_card (subset_inter h (mem_powersetCard.mp g).1)).trans (side_inter_card n i j hij)
    omega
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 2)
    (fun c => ∀ i, ¬ c ⊆ side n i)
  rw [show ((univ.powersetCard 2).filter fun c => ¬ ∀ i, ¬ c ⊆ side n i) =
    univ.biUnion (fun i => (side n i).powersetCard 2) by
      ext; simp [mem_powersetCard];grind, card_biUnion hd] at hh
  simpa [chords,side_card,point_card,add_comm] using hh

lemma crossings_count (n : ℕ) :
    (crossings n).card + 3 * ((n+2).choose 4 + (n+2).choose 3 * (2*n+1)) =
      (3*n+3).choose 4 := by
  let B := fun i => (univ.powersetCard 4).filter fun q => 2 < (q ∩ side n i).card
  have hd : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro q h g
    simp [B,mem_powersetCard] at h g
    have := card_le_card (show q ∩ side n i ∪ q ∩ side n j ⊆ q by grind)
    have := card_le_card (show (q ∩ side n i) ∩ (q ∩ side n j) ⊆ side n i ∩ side n j by grind)
    have := card_union_add_card_inter (q ∩ side n i) (q ∩ side n j)
    have := side_inter_card n i j hij
    omega
  have hh := card_filter_add_card_filter_not (s := (univ : Finset (Point n)).powersetCard 4)
    (fun q => ∀ i, (q ∩ side n i).card ≤ 2)
  rw [show ((univ.powersetCard 4).filter fun q => ¬ ∀ i, (q ∩ side n i).card ≤ 2) =
    univ.biUnion B by ext; simp [B],card_biUnion hd] at hh
  simpa [crossings,B,bad_card,side_card,point_card,add_comm,
    show 3+3*n-(n+2) = 2*n+1 by omega] using hh

end OMA.P_oeis_a367118

open OMA.P_oeis_a367118 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367118.main := by
  intro n
  have hd := chords_count n
  have hx := crossings_count n
  qify at hd hx
  norm_num [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_eval,
    Nat.factorial] at hd hx
  simp [a,point_card]
  linarith
