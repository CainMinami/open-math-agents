import OMAStatements.S_mo_194345_c2

namespace OMA.S_mo_194345_c2
open Finset

private theorem splitSum {α : Type} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] (f : Finset α → ℕ) :
    (∑ X ∈ S.powerset, f X) =
      ∑ A ∈ (S.filter p).powerset, ∑ B ∈ (S.filter (fun x => ¬ p x)).powerset,
        f (A ∪ B) := by
  refine Eq.trans ?_ (sum_product _ _ (fun z : Finset α × Finset α => f (z.1 ∪ z.2)))
  refine sum_bij' (fun X _ => (X.filter p, X.filter (fun x => ¬ p x)))
    (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro X h
    have hX := mem_powerset.mp h
    exact mem_product.mpr ⟨mem_powerset.mpr (fun _ hx => mem_filter.mpr ⟨hX (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩),
      mem_powerset.mpr (fun _ hx => mem_filter.mpr ⟨hX (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset
      ((mem_powerset.mp ha).trans (filter_subset _ _))
      ((mem_powerset.mp hb).trans (filter_subset _ _)))
  · intro X _
    ext x
    simp only [mem_union, mem_filter]
    tauto
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hA : ∀ x ∈ A, p x := fun _ hx => (mem_filter.mp (mem_powerset.mp ha hx)).2
    have hB : ∀ x ∈ B, ¬ p x := fun _ hx => (mem_filter.mp (mem_powerset.mp hb hx)).2
    apply Prod.ext <;> ext x <;> simp only [mem_filter, mem_union] <;>
      specialize hA x <;> specialize hB x <;> tauto
  · intro X _
    apply congrArg f
    ext x
    simp only [mem_union, mem_filter]
    tauto

private theorem kernelSum (a b u v d t : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (t+1),
      (if a = i ∧ u = j then 1 else 0 : ℕ) *
      (if b = d-i ∧ v = t-j then 1 else 0)) =
    if a+b = d ∧ u+v = t then 1 else 0 := by
  by_cases ha : a < d+1
  · rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · by_cases hu : u < t+1
      · rw [sum_eq_single_of_mem u (mem_range.mpr hu)]
        · simp only [and_self, if_true, one_mul]
          simp only [show (b = d-a ∧ v = t-u) ↔ (a+b = d ∧ u+v = t) by omega]
        · intro j _ hj
          simp [Ne.symm hj]
      · rw [if_neg (by omega), sum_eq_zero]
        intro j hj
        have := mem_range.mp hj
        simp [show u ≠ j by omega]
    · intro i _ hi
      simp [Ne.symm hi]
  · rw [if_neg (by omega), sum_eq_zero]
    intro i hi
    have := mem_range.mp hi
    simp [show a ≠ i by omega]

private theorem exchange {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℕ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, f i j k) =
    ∑ k ∈ u, ∑ i ∈ s, ∑ j ∈ t, f i j k := by
  rw [sum_comm (s := u)]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem convolution {n : ℕ} (L R U V C : Family n) (d t : ℕ) :
    (∑ i ∈ range (d+1), ∑ j ∈ range (t+1),
      table L U C i j * table R V C (d-i) (t-j)) =
    ∑ A ∈ L.powerset, ∑ B ∈ R.powerset,
      if A.card + B.card = d ∧ oddCount U (A ∪ C) + oddCount V (B ∪ C) = t
      then 1 else 0 := by
  simp only [table, sum_mul]
  simp only [mul_sum]
  rw [exchange]
  refine sum_congr rfl fun A _ => ?_
  rw [exchange]
  refine sum_congr rfl fun B _ => ?_
  exact kernelSum _ _ _ _ _ _

private theorem separate {n : ℕ} {s : Finset (Fin n)} (hs : s ∈ triples n)
    (hl : usesLeft s) {q : Finset (Fin n)} (hq : q ∈ rightEdges n) : ¬ q ⊆ s := by
  obtain ⟨p,hp,hps⟩ := hl
  obtain ⟨hp,lp⟩ := mem_filter.mp hp
  obtain ⟨hq,rq⟩ := mem_filter.mp hq
  have hd : Disjoint p q := disjoint_left.mpr fun x hx hy => (lp x hx).not_ge (rq x hy)
  have cp := (mem_powersetCard.mp hp).2
  have cq := (mem_powersetCard.mp (mem_filter.mp hq).1).2
  have cs := (mem_powersetCard.mp hs).2
  intro hqs
  have h := card_le_card (union_subset hps hqs)
  rw [card_union_of_disjoint hd] at h
  omega

private theorem decompose {n : ℕ} (A B C : Family n)
    (ha : A ⊆ leftEdges n) (hb : B ⊆ rightEdges n) :
    oddCount (triples n) (A ∪ (B ∪ C)) =
    oddCount ((triples n).filter usesLeft) (A ∪ C) +
    oddCount ((triples n).filter (fun s => ¬ usesLeft s)) (B ∪ C) := by
  unfold oddCount
  rw [← card_filter_add_card_filter_not usesLeft, filter_comm,
    filter_comm _ (fun s => ¬ usesLeft s)]
  congr 1
  · apply congrArg Finset.card
    apply filter_congr
    intro s hs
    obtain ⟨hs,hl⟩ := mem_filter.mp hs
    have h : (A ∪ (B ∪ C)).filter (fun p => p ⊆ s) = (A ∪ C).filter (fun p => p ⊆ s) := by
      ext q
      have hn : q ∈ B → ¬ q ⊆ s := fun hq => separate hs hl (hb hq)
      simp only [mem_filter, mem_union]
      tauto
    simp only [h]
  · apply congrArg Finset.card
    apply filter_congr
    intro s hs
    have h : (A ∪ (B ∪ C)).filter (fun p => p ⊆ s) = (B ∪ C).filter (fun p => p ⊆ s) := by
      ext q
      have hn : q ∈ A → ¬ q ⊆ s := fun hq hqs => (mem_filter.mp hs).2 ⟨q,ha hq,hqs⟩
      simp only [mem_filter, mem_union]
      tauto
    simp only [h]

private theorem edgeTotal {n : ℕ} (A B C : Family n)
    (ha : A ⊆ leftEdges n) (hb : B ⊆ rightEdges n) (hc : C ⊆ crossing n) :
    (A ∪ (B ∪ C)).card = A.card + (B.card + C.card) := by
  have hd : Disjoint B C := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp (hc hy)).2 (mem_filter.mp (hb hx)).2
  have hr : B ∪ C ⊆ rest n := union_subset (hb.trans (filter_subset _ _))
    (hc.trans (filter_subset _ _))
  have hd' : Disjoint A (B ∪ C) := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp (hr hy)).2 (mem_filter.mp (ha hx)).2
  rw [card_union_of_disjoint hd', card_union_of_disjoint hd]

end OMA.S_mo_194345_c2

open Finset OMA.S_mo_194345_c2

theorem OMA.solution : type_of% @OMA.S_mo_194345_c2.main := by
  intro n e t
  unfold count formula
  rw [card_eq_sum_ones, sum_filter, splitSum (pairs n) leftSide]
  simp_rw [splitSum ((pairs n).filter (fun s => ¬ leftSide s)) rightSide]
  rw [exchange]
  refine sum_congr rfl fun C hC => ?_
  have hc : C ⊆ crossing n := mem_powerset.mp hC
  by_cases h : C.card ≤ e
  · rw [if_pos h, convolution]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    have ha : A ⊆ leftEdges n := mem_powerset.mp hA
    have hb : B ⊆ rightEdges n := mem_powerset.mp hB
    rw [edgeTotal A B C ha hb hc, decompose A B C ha hb]
    simp only [show (A.card + (B.card + C.card) = e) ↔ A.card + B.card = e - C.card by omega]
  · rw [if_neg h]
    refine sum_eq_zero fun A hA => sum_eq_zero fun B hB => ?_
    rw [edgeTotal A B C (mem_powerset.mp hA) (mem_powerset.mp hB) hc]
    exact if_neg (by omega)

