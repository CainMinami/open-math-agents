import OMAReductions.R_Green2_green_2_R2

-- Step Green2.green_2.R2.H1: hypothesis H1 of reduction Green2.green_2.R2
-- Credit: @Cameron-Lyons
-- Reduction Green2.green_2.R2 is by @yuka30240.
-- Idea: for b = max X the set of a in X with a = b or a + b in Y injects into Y in [b, 2b),
-- which has at most as many points as Y has doubling exits by an injection on the complement.
-- Remove b together with these points and induct.

open Finset

-- Double points above the cutoff and leave smaller points fixed.
lemma OMA.key (Y : Finset ℤ) {b : ℤ} (hb : 0 < b) :
    (Y.filter (λ y ↦ b ≤ y ∧ y < 2 * b)).card ≤ (Y.filter (λ z ↦ z + z ∉ Y)).card := by
  have h : (Y.filter (λ z ↦ z + z ∈ Y)).card ≤
      (Y.filter (λ y ↦ ¬ (b ≤ y ∧ y < 2 * b))).card := by
    apply card_le_card_of_injOn (λ z ↦ if z < b then z else z + z)
    · intro z hz
      simp at hz ⊢
      grind
    · intro x _ y _ he
      grind
  grind [card_filter_add_card_filter_not]

theorem OMA.solution : OMA.R_Green2_green_2_R2.H1 := by
  intro X Y
  induction X using strongInduction with
  | H X ih =>
    intro hXY hpos
    by_cases hX : X.Nonempty
    · let b := X.max' hX
      have hbX : b ∈ X := X.max'_mem hX
      have hb0 := hpos b (hXY hbX)
      let N := X.filter (λ a ↦ a = b ∨ a + b ∈ Y)
      let X' := X.filter (λ a ↦ ¬ (a = b ∨ a + b ∈ Y))
      have hsub : X' ⊂ X := filter_ssubset.mpr ⟨b, hbX, by simp⟩
      have ⟨S', hS', hind, hcard⟩ := ih X' hsub ((filter_subset _ _).trans hXY) hpos
      have hsplit : #N + #X' = #X := card_filter_add_card_filter_not (s := X) _
      have hNcard : #N ≤ (Y.filter (λ z ↦ z + z ∉ Y)).card := by
        refine le_trans ?_ (OMA.key Y hb0)
        apply card_le_card_of_injOn (λ a ↦ if a = b then b else a + b)
        · intro a ha
          simp [N] at ha ⊢
          have hab : a ≤ b := X.le_max' a ha.1
          have := hpos a (hXY ha.1)
          have := hXY hbX
          grind
        · intro a1 ha1 a2 ha2 h
          simp [N] at ha1 ha2
          grind
      have ex {a} (ha : a ∈ S') : a ∈ X ∧ a ≠ b ∧ a+b ∉ Y := by
        simpa only [X', mem_filter, not_or] using hS' ha
      refine ⟨insert b S', insert_subset hbX (hS'.trans (filter_subset _ _)), ?_, ?_⟩
      · intro a ha c hc hne
        simp only [mem_insert] at ha hc
        grind
      · rw [card_insert_of_notMem (λ h ↦ (ex h).2.1 rfl), Nat.succ_mul]
        omega
    · exact ⟨∅, empty_subset _, by simp, by simp [not_nonempty_iff_eq_empty.1 hX]⟩
