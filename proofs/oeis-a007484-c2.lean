import OMAStatements.S_oeis_a007484_c2

namespace OMA.S_oeis_a007484_c2

open Finset

private def withTop (n : ℕ) : Finset (Finset ℕ) :=
  (validSubsets n).filter (fun S => 2 * n ∈ S)

private def withoutTop (n : ℕ) : Finset (Finset ℕ) :=
  (validSubsets n).filter (fun S => 2 * n ∉ S)

private lemma card_split (n : ℕ) :
    b n = (withTop n).card + (withoutTop n).card := by
  unfold b withTop withoutTop
  exact (Finset.card_filter_add_card_filter_not (fun S => 2 * n ∈ S)).symm

private lemma restrict_mem {n : ℕ} {T : Finset ℕ} (hT : T ∈ validSubsets (n + 1)) :
    T ∩ Icc 1 (2 * n) ∈ validSubsets n := by
  simp only [validSubsets, mem_filter, mem_powerset] at hT ⊢
  refine ⟨inter_subset_right, fun k hk hodd => ?_⟩
  have ⟨hkT, hkI⟩ := mem_inter.mp hk
  simp only [mem_Icc] at hkI
  rcases hT.2 k hkT hodd with h1 | h2
  · left; have := mem_Icc.mp (hT.1 h1); exact mem_inter.mpr ⟨h1, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · right; have := mem_Icc.mp (hT.1 h2); exact mem_inter.mpr ⟨h2, mem_Icc.mpr ⟨by omega, by omega⟩⟩

private lemma withTop_succ_card (n : ℕ) :
    (withTop (n + 1)).card = 2 * b n := by
  let f : Bool × Finset ℕ → Finset ℕ := fun p =>
    if p.1 then insert (2 * n + 1) (insert (2 * n + 2) p.2) else insert (2 * n + 2) p.2
  have hset : withTop (n + 1) = (univ ×ˢ validSubsets n).image f := by
    ext T
    simp only [withTop, validSubsets, mem_filter, mem_powerset, mem_image, mem_product, mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨hTsub, hTval⟩, h2n2⟩
      set S := T ∩ Icc 1 (2 * n)
      have hS : S ⊆ Icc 1 (2 * n) ∧ ∀ k ∈ S, k % 2 = 1 → k - 1 ∈ S ∨ k + 1 ∈ S := by
        have h0 := restrict_mem (mem_filter.mpr ⟨mem_powerset.mpr hTsub, hTval⟩)
        simp only [validSubsets, mem_filter, mem_powerset] at h0
        exact h0
      refine ⟨(decide (2 * n + 1 ∈ T), S), hS, ?_⟩
      ext x
      simp only [f, S]
      by_cases h1 : 2 * n + 1 ∈ T
      · simp only [h1, decide_true, ↓reduceIte, mem_insert, mem_inter, mem_Icc]
        constructor
        · rintro (rfl | rfl | ⟨hxT, _⟩)
          · exact h1
          · exact h2n2
          · exact hxT
        · intro hxT
          have hxI := mem_Icc.mp (hTsub hxT)
          by_cases hx1 : x = 2 * n + 1
          · exact Or.inl hx1
          · by_cases hx2 : x = 2 * n + 2
            · exact Or.inr (Or.inl hx2)
            · exact Or.inr (Or.inr ⟨hxT, by omega, by omega⟩)
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_inter, mem_Icc]
        constructor
        · rintro (rfl | ⟨hxT, _⟩)
          · exact h2n2
          · exact hxT
        · intro hxT
          have hxI := mem_Icc.mp (hTsub hxT)
          by_cases h2 : x = 2 * n + 2
          · exact Or.inl h2
          · right; have hx1 : x ≠ 2 * n + 1 := fun h => h1 (h ▸ hxT); exact ⟨hxT, by omega, by omega⟩
    · rintro ⟨⟨fl, S⟩, ⟨hSsub, hSval⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        cases fl <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hx
        · rcases hx with rfl | hxS
          · exact mem_Icc.mpr ⟨by omega, by omega⟩
          · have := mem_Icc.mp (hSsub hxS); exact mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases hx with rfl | rfl | hxS
          · exact mem_Icc.mpr ⟨by omega, by omega⟩
          · exact mem_Icc.mpr ⟨by omega, by omega⟩
          · have := mem_Icc.mp (hSsub hxS); exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk hodd
        cases fl <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hk ⊢
        · rcases hk with rfl | hkS
          · omega
          · rcases hSval k hkS hodd with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr (Or.inr h2)
        · rcases hk with rfl | rfl | hkS
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · omega
          · rcases hSval k hkS hodd with h1 | h2
            · exact Or.inl (Or.inr (Or.inr h1))
            · exact Or.inr (Or.inr (Or.inr h2))
      · cases fl <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] <;> omega
  rw [hset, card_image_of_injOn, card_product, card_univ, Fintype.card_bool]
  · rfl
  · rintro ⟨fl1, S1⟩ h1 ⟨fl2, S2⟩ h2 heq
    have hS1 := (mem_powerset.mp (mem_filter.mp (mem_product.mp h1).2).1)
    have hS2 := (mem_powerset.mp (mem_filter.mp (mem_product.mp h2).2).1)
    have hfl : fl1 = fl2 := by
      have hm : (2 * n + 1 ∈ f (fl1, S1)) ↔ (2 * n + 1 ∈ f (fl2, S2)) := by rw [heq]
      cases fl1 <;> cases fl2 <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hm
      · rfl
      · exfalso
        have hmem : 2 * n + 1 ∈ S1 := by
          rcases hm.mpr (Or.inl trivial) with h | h
          · omega
          · exact h
        have := mem_Icc.mp (hS1 hmem); omega
      · exfalso
        have hmem : 2 * n + 1 ∈ S2 := by
          rcases hm.mp (Or.inl trivial) with h | h
          · omega
          · exact h
        have := mem_Icc.mp (hS2 hmem); omega
      · rfl
    subst hfl
    congr 1
    ext x
    have hm : (x ∈ f (fl1, S1)) ↔ (x ∈ f (fl1, S2)) := by rw [heq]
    constructor
    · intro hx
      have hxI := mem_Icc.mp (hS1 hx)
      cases fl1 <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hm
      · rcases hm.mp (Or.inr hx) with h | h
        · omega
        · exact h
      · rcases hm.mp (Or.inr (Or.inr hx)) with h | h | h
        · omega
        · omega
        · exact h
    · intro hx
      have hxI := mem_Icc.mp (hS2 hx)
      cases fl1 <;> simp only [f, Bool.false_eq_true, ↓reduceIte, mem_insert] at hm
      · rcases hm.mpr (Or.inr hx) with h | h
        · omega
        · exact h
      · rcases hm.mpr (Or.inr (Or.inr hx)) with h | h | h
        · omega
        · omega
        · exact h

private lemma withoutTop_succ_card (n : ℕ) :
    (withoutTop (n + 1)).card = b n + (withTop n).card := by
  have hdisj : Disjoint (validSubsets n) ((withTop n).image (insert (2 * n + 1))) := by
    rw [disjoint_left]
    intro T hT1 hT2
    obtain ⟨S, _, rfl⟩ := mem_image.mp hT2
    have hsub := mem_powerset.mp (mem_filter.mp hT1).1
    have := mem_Icc.mp (hsub (mem_insert_self (2 * n + 1) S))
    omega
  have hset : withoutTop (n + 1) = validSubsets n ∪ (withTop n).image (insert (2 * n + 1)) := by
    ext T
    simp only [withoutTop, withTop, validSubsets, mem_filter, mem_powerset, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hTsub, hTval⟩, h2n2⟩
      by_cases h1 : 2 * n + 1 ∈ T
      · right
        set S := T ∩ Icc 1 (2 * n)
        have hS : S ⊆ Icc 1 (2 * n) ∧ ∀ k ∈ S, k % 2 = 1 → k - 1 ∈ S ∨ k + 1 ∈ S := by
          have h0 := restrict_mem (mem_filter.mpr ⟨mem_powerset.mpr hTsub, hTval⟩)
          simp only [validSubsets, mem_filter, mem_powerset] at h0
          exact h0
        have h2n : 2 * n ∈ S := by
          rcases hTval (2 * n + 1) h1 (by omega) with h | h
          · have h0 : 2 * n ∈ T := by simpa using h
            have hI := mem_Icc.mp (hTsub h0)
            exact mem_inter.mpr ⟨h0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
          · exact absurd (by rwa [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]) h2n2
        refine ⟨S, ⟨hS, h2n⟩, ?_⟩
        ext x
        simp only [S, mem_insert, mem_inter, mem_Icc]
        constructor
        · rintro (rfl | ⟨hxT, _⟩)
          · exact h1
          · exact hxT
        · intro hxT
          have hxI := mem_Icc.mp (hTsub hxT)
          by_cases hx1 : x = 2 * n + 1
          · exact Or.inl hx1
          · right; have hx2 : x ≠ 2 * n + 2 := fun h => h2n2 (by rwa [show 2 * (n + 1) = 2 * n + 2 by omega, ← h]); exact ⟨hxT, by omega, by omega⟩
      · left
        refine ⟨fun x hx => ?_, hTval⟩
        have hxI := mem_Icc.mp (hTsub hx)
        have hx1 : x ≠ 2 * n + 1 := fun h => h1 (h ▸ hx)
        have hx2 : x ≠ 2 * n + 2 := fun h => h2n2 (by rwa [show 2 * (n + 1) = 2 * n + 2 by omega, ← h])
        exact mem_Icc.mpr ⟨hxI.1, by omega⟩
    · rintro (⟨hTsub, hTval⟩ | ⟨S, ⟨⟨hSsub, hSval⟩, h2n⟩, rfl⟩)
      · refine ⟨⟨fun x hx => ?_, hTval⟩, fun h => ?_⟩
        · have hxI := mem_Icc.mp (hTsub hx); exact mem_Icc.mpr ⟨hxI.1, by omega⟩
        · have := mem_Icc.mp (hTsub h); omega
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxS
          · exact mem_Icc.mpr ⟨by omega, by omega⟩
          · have := mem_Icc.mp (hSsub hxS); exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k hk hodd
          rcases mem_insert.mp hk with rfl | hkS
          · exact Or.inl (mem_insert_of_mem (by simpa using h2n))
          · rcases hSval k hkS hodd with h1 | h2
            · exact Or.inl (mem_insert_of_mem h1)
            · exact Or.inr (mem_insert_of_mem h2)
        · intro h
          rcases mem_insert.mp h with h1 | h2
          · omega
          · have := mem_Icc.mp (hSsub h2); omega
  rw [hset, card_union_of_disjoint hdisj, card_image_of_injOn]
  · rfl
  · intro S1 h1 S2 h2 heq
    have hS1 := mem_powerset.mp (mem_filter.mp (mem_filter.mp h1).1).1
    have hS2 := mem_powerset.mp (mem_filter.mp (mem_filter.mp h2).1).1
    ext x
    have hm : (x ∈ insert (2 * n + 1) S1) ↔ (x ∈ insert (2 * n + 1) S2) := by rw [heq]
    simp only [mem_insert] at hm
    constructor
    · intro hx
      have := mem_Icc.mp (hS1 hx)
      rcases hm.mp (Or.inr hx) with h | h
      · omega
      · exact h
    · intro hx
      have := mem_Icc.mp (hS2 hx)
      rcases hm.mpr (Or.inr hx) with h | h
      · omega
      · exact h

private lemma b_rec (n : ℕ) : b (n + 2) = 3 * b (n + 1) + 2 * b n := by
  have h1 := card_split (n + 2)
  have h2 : (withTop (n + 2)).card = 2 * b (n + 1) := withTop_succ_card (n + 1)
  have h3 : (withoutTop (n + 2)).card = b (n + 1) + (withTop (n + 1)).card := withoutTop_succ_card (n + 1)
  have h4 := withTop_succ_card n
  omega

private lemma b_zero : b 0 = 1 := by decide
private lemma b_one : b 1 = 3 := by decide
private lemma b_two : b 2 = 11 := by decide
private lemma b_three : b 3 = 39 := by decide

private lemma proof_main : ∀ n : ℕ, 8 * a n = b (n + 2) + c (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [a, c, b_two]
  | one => simp [a, c, b_three]
  | more n ih0 ih1 =>
    have hb : b (n + 4) = 3 * b (n + 3) + 2 * b (n + 2) := b_rec (n + 2)
    have ha : a (n + 2) = 3 * a (n + 1) + 2 * a n := rfl
    have hc : c (n + 3) = 3 * c (n + 2) + 2 * c (n + 1) := rfl
    change 8 * a (n + 2) = b (n + 4) + c (n + 3)
    change 8 * a (n + 1) = b (n + 3) + c (n + 2) at ih1
    omega

end OMA.S_oeis_a007484_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a007484_c2.main :=
  OMA.S_oeis_a007484_c2.proof_main
