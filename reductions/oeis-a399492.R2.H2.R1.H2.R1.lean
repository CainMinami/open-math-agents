import OMAReductions.R_oeis_a399492_R2_H2_R1

/-!
# Early long matches and earlier-gap windows in A399492

Source: https://oeis.org/A399492
Credit: @Mate30012

The parent counts a clipped stock of nonsingleton matches at large queried
widths. Length-two intervals have total mass at most N regardless of the
widths selected. Split the remaining stock at the first singleton of its
width. A late long equal-width interval lies entirely after that singleton:
its total width equals an earlier gap before its start. Consequently late
long intervals inject into windows whose total width is at most an earlier
gap, without testing queried widths or equal-width matches. This is weaker
than counting all windows of consecutive bad adjacent-pair starts. A
uniform fixed block recovery length (R1.H2.R1.H2) would imply the window
capacity condition: for each start, at most that many ends fit below an
earlier gap. This leaves an early, large-width clipped stock hypothesis
and an earlier-gap window-capacity hypothesis. Neither is asserted proved.

The array definitions are due to @gblacher2; strict monotonicity of the
original sequence is proved by the accepted argument of @winsid96's
R1.H1.R3 reduction (blob 9c768cdc4b43a604b30710daec5a0d4be8b2f8ee),
and the
parent clipped packing reduction is due to @Ironstarboy (R2.H2.R1).
-/

open Finset OMA.S_oeis_a399492
open scoped Classical

namespace OMA.R_oeis_a399492_R2_H2_R1_H2_R1

lemma size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

lemma old_value (n i : ℕ) (hi : i≤n) :
    (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
  cases n with
  | zero => have : i=0 := by omega
            subst i; rfl
  | succ n =>
    have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
    have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
    rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
    simp only [termsThrough,Array.getElem_push_lt in0]

lemma prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    by_cases lt : i≤n
    · exact (old_value n i lt).trans (ih lt)
    · obtain rfl : i=n+1 := by omega
      rfl

lemma next_eq (n : ℕ) :
    let gap := fun i : ℕ => a (i+1)-a i
    let pairs := fun n D : ℕ => ((range (n+1)) ×ˢ (range (n+1))).filter
      fun z : ℕ × ℕ => z.1 < z.2 ∧ a z.2 - a z.1 = D
    a (n+1+1) = a (n+1)+1+(pairs (n+1) (gap n)).card := by
  intro gap pairs
  let A := termsThrough (n+1)
  let x := A[n+1]!
  let D := x-A[n]!
  let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
  have heq : source=pairs (n+1) (gap n) := by
    ext z
    simp only [source,pairs,mem_filter,mem_product,mem_range]
    apply and_congr_right
    rintro ⟨h1,h2⟩
    simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
      prefix_eq (n+1) _ (by omega : z.2≤n+1),
      prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
  have hs : A.size=n+2 := size_prefix _
  change (A.push (x+1+source.card))[n+2]! = _
  have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
  rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
  simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
  rfl

lemma increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  rintro (_|n)
  · change 0 < 1
    decide
  · have h := next_eq n
    dsimp only at h
    omega


lemma late_start {t i j : ℕ}
    (late : t+1 < j) (hwidth : a (t+1)-a t = a j-a i) :
    t < i := by
  have mono : StrictMono a := increasing
  by_contra negat
  have it : i ≤ t := by omega
  have h1 := mono.monotone it
  have h2 := mono late
  have h3 := mono (by omega : t<t+1)
  omega

lemma card_sum_fibres_le (S : Finset ℕ) (T : Finset (ℕ × ℕ)) :
    (∑ d ∈ S, (T.filter fun z => a z.2-a z.1 = d).card) ≤ T.card := by
  rw [sum_card_fiberwise_eq_card_filter T S (fun z => a z.2-a z.1)]
  exact card_le_card (filter_subset _ _)

lemma clipped_add (b t e l s : ℕ) (h : b ≤ t+e+l) :
    min b s ≤ t+min e s+l := by
  by_cases he : e ≤ s
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans h
  · rw [min_eq_right (by omega : s ≤ e)]
    have hb := min_le_right b s
    omega

/-- Only early long matches are charged, and only at large queried widths. -/
def H1 : Prop :=
  let g (i : ℕ) := a (i+1)-a i
  ∃ K C : ℕ, ∀ n : ℕ,
    let long := ((range (n+1) ×ˢ range (n+1)).filter
      fun z : ℕ × ℕ => z.1+3 ≤ z.2)
    let late := long.filter (fun z => ∃ t : ℕ, t+1 < z.2 ∧ g t = a z.2-a z.1)
    let early := long \ late
    ∑ d ∈ ((range n).image g).filter (fun d => K*n.sqrt < d),
      min ((early.filter (fun z => a z.2-a z.1 = d)).card) n.sqrt ≤ C*n

/-- Long windows whose total width does not exceed an earlier gap at their
start. No equality to a queried width or later query is required. -/
def H2 : Prop :=
  let g (i : ℕ) := a (i+1)-a i
  ∃ C : ℕ, ∀ n : ℕ,
    let long := ((range (n+1) ×ˢ range (n+1)).filter
      fun z : ℕ × ℕ => z.1+3 ≤ z.2)
    (long.filter fun z => ∃ t : ℕ, t < z.1 ∧ a z.2-a z.1 ≤ g t).card ≤ C*n


lemma late_sub_runs (G : Finset (ℕ × ℕ)) :
    G.filter (fun z => ∃ t : ℕ, t+1 < z.2 ∧ a (t+1)-a t = a z.2-a z.1) ⊆
      G.filter (fun z => ∃ t : ℕ, t < z.1 ∧ a z.2-a z.1 ≤ a (t+1)-a t) := by
  intro z hz
  obtain ⟨hg, t, ht, he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hg, t, late_start ht he, he.symm.le⟩

lemma two_card (n : ℕ) :
    (((range (n+1) ×ˢ range (n+1)).filter
      (fun z : ℕ × ℕ => z.2 = z.1+2))).card ≤ n := by
  have h' : (((range (n+1) ×ˢ range (n+1)).filter
      (fun z : ℕ × ℕ => z.2 = z.1+2))).card ≤ (range n).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨hr, hz2⟩ := mem_filter.mp hz
      have h2 := mem_range.mp (mem_product.mp hr).2
      exact mem_range.mpr (by omega)
    · intro z hz q hq hsame
      have hz2 := (mem_filter.mp hz).2
      have hq2 := (mem_filter.mp hq).2
      change z.1 = q.1 at hsame
      exact Prod.ext hsame (by omega)
  simpa only [card_range] using h'

lemma cover_two_long (R : Finset (ℕ × ℕ)) :
    ∀ z ∈ R, z.1 < z.2 → z.2 ≠ z.1+1 →
      z ∈ R.filter (fun z => z.2 = z.1+2) ∨
      z ∈ R.filter (fun z => z.1+3 ≤ z.2) := by
  intro z hz hlt hn
  by_cases ht : z.2 = z.1+2
  · exact Or.inl (mem_filter.mpr ⟨hz, ht⟩)
  · exact Or.inr (mem_filter.mpr ⟨hz, by omega⟩)

lemma part_subset
    (R T G L : Finset (ℕ × ℕ))
    (hcover : ∀ z ∈ R, z.1 < z.2 → z.2 ≠ z.1+1 → z ∈ T ∨ z ∈ G)
    (d : ℕ) :
    ((R.filter (fun z => z.1 < z.2 ∧ a z.2-a z.1 = d)).filter
        (fun z => ¬z.2 = z.1+1)) ⊆
      (T.filter (fun z => a z.2-a z.1 = d)) ∪
      ((G \ L).filter (fun z => a z.2-a z.1 = d)) ∪
      (L.filter (fun z => a z.2-a z.1 = d)) := by
  intro z hz
  obtain ⟨h0, hn⟩ := mem_filter.mp hz
  obtain ⟨hr, hl, hw⟩ := mem_filter.mp h0
  rcases hcover z hr hl hn with ht | hg
  · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht, hw⟩))))
  · by_cases hlate : z ∈ L
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hlate, hw⟩))
    · have hearly : z ∈ G \ L := mem_sdiff.mpr ⟨hg, hlate⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hearly, hw⟩))))

lemma card_three_union_le (X Y Z : Finset (ℕ × ℕ)) :
    (X ∪ Y ∪ Z).card ≤ X.card + Y.card + Z.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

lemma part_card
    (R T G L : Finset (ℕ × ℕ))
    (hcover : ∀ z ∈ R, z.1 < z.2 → z.2 ≠ z.1+1 → z ∈ T ∨ z ∈ G)
    (d : ℕ) :
    ((R.filter (fun z => z.1 < z.2 ∧ a z.2-a z.1 = d)).filter
        (fun z => ¬z.2 = z.1+1)).card ≤
    (T.filter (fun z => a z.2-a z.1 = d)).card +
    ((G \ L).filter (fun z => a z.2-a z.1 = d)).card +
    (L.filter (fun z => a z.2-a z.1 = d)).card := by
  exact (card_le_card (part_subset R T G L hcover d)).trans (card_three_union_le _ _ _)

lemma sum_parts
    (R T G L U : Finset (ℕ × ℕ)) (S : Finset ℕ) (s X Y Z : ℕ)
    (hcover : ∀ z ∈ R, z.1 < z.2 → z.2 ≠ z.1+1 → z ∈ T ∨ z ∈ G)
    (hT : T.card ≤ X) (hL : L ⊆ U) (hU : U.card ≤ Z)
    (hE : (∑ d ∈ S, min (((G \ L).filter (fun z => a z.2-a z.1 = d)).card) s) ≤ Y) :
    (∑ d ∈ S, min (((R.filter (fun z => z.1 < z.2 ∧ a z.2-a z.1 = d)).filter
      (fun z => ¬z.2 = z.1+1)).card) s) ≤ X+Y+Z := by
  let f (V : Finset (ℕ × ℕ)) (d : ℕ) := (V.filter (fun z => a z.2-a z.1 = d)).card
  let N (d : ℕ) := ((R.filter (fun z => z.1 < z.2 ∧ a z.2-a z.1 = d)).filter
    (fun z => ¬z.2 = z.1+1)).card
  change (∑ d ∈ S, min (N d) s) ≤ X+Y+Z
  change (∑ d ∈ S, min (f (G \ L) d) s) ≤ Y at hE
  have ht : (∑ d ∈ S, f T d) ≤ X := (card_sum_fibres_le S T).trans hT
  have hl : (∑ d ∈ S, f L d) ≤ Z :=
    (card_sum_fibres_le S L).trans ((card_le_card hL).trans hU)
  calc
    (∑ d ∈ S, min (N d) s) ≤
        ∑ d ∈ S, (f T d + min (f (G \ L) d) s + f L d) :=
      sum_le_sum (fun d _ => clipped_add _ _ _ _ _ (part_card R T G L hcover d))
    _ = (∑ d ∈ S, f T d) + (∑ d ∈ S, min (f (G \ L) d) s) +
          (∑ d ∈ S, f L d) := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ X+Y+Z := Nat.add_le_add (Nat.add_le_add ht hE) hl

/-- Removing two-gap and late-window mass reduces the parent's clipped
high-width estimate to the early stock and earlier-gap window capacity. -/
theorem main : H1 → H2 → OMA.R_oeis_a399492_R2_H2_R1.H2 := by
  rintro ⟨K,C,h⟩ ⟨B,hB⟩
  refine ⟨K,C+B+1, ?_⟩
  intro n
  let g (i : ℕ) := a (i+1)-a i
  let rect := range (n+1) ×ˢ range (n+1)
  let two := rect.filter (fun z : ℕ × ℕ => z.2 = z.1+2)
  let long := rect.filter (fun z : ℕ × ℕ => z.1+3 ≤ z.2)
  let late := long.filter (fun z => ∃ t : ℕ, t+1 < z.2 ∧ g t = a z.2-a z.1)
  let runs := long.filter (fun z => ∃ t : ℕ, t < z.1 ∧ a z.2-a z.1 ≤ g t)
  let S := ((range n).image g).filter (fun d => K*n.sqrt < d)
  have hc : ∀ z ∈ rect, z.1 < z.2 → z.2 ≠ z.1+1 → z ∈ two ∨ z ∈ long :=
    cover_two_long rect
  have ht : two.card ≤ n := two_card n
  have hl : late ⊆ runs := late_sub_runs long
  have hu : runs.card ≤ B*n := hB n
  have he : (∑ d ∈ S, min (((long \ late).filter
    (fun z => a z.2-a z.1 = d)).card) n.sqrt) ≤ C*n := h n
  have hb : n+C*n+B*n ≤ (C+B+1)*n := by
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  exact (sum_parts rect two long late runs S n.sqrt n (C*n) (B*n) hc ht hl hu he).trans hb

end OMA.R_oeis_a399492_R2_H2_R1_H2_R1
