import OMAStatements.S_mo_448180_c2

namespace OMA.S_mo_448180_c2

private def words (S : Finset ℕ) (i : ℕ) (a : Option ℤ) (M : List ℤ) :=
  M.permutations'.toFinset.filter (fun w => matchesAt S i a w)

private lemma countWords (S : Finset ℕ) (i : ℕ) (a : Option ℤ)
    (M : List ℤ) (n : ℕ) (h : M.length = n) :
    (words S i a M).card = score S i a M n := by
  induction n generalizing i a M with
  | zero =>
    have hm := List.length_eq_zero_iff.mp h
    subst M
    rfl
  | succ n ih =>
    let tail := fun x : ℤ => words S (i+1) (some x) (M.erase x)
    let group := fun x : ℤ => if step a x = decide (i ∈ S) then
      (tail x).image (List.cons x) else ∅
    have mem (x : ℤ) (w : List ℤ) : w ∈ group x ↔
        step a x = decide (i ∈ S) ∧ ∃ v ∈ tail x, x :: v = w := by
      by_cases hx : step a x = decide (i ∈ S) <;> simp [group, hx]
    have splitWords : words S i a M = M.toFinset.biUnion group := by
      ext w
      simp only [words, Finset.mem_filter, List.mem_toFinset, List.mem_permutations',
        Finset.mem_biUnion, mem, tail]
      constructor
      · rintro ⟨hp, hw⟩
        cases w with
        | nil => have hl := hp.length_eq; simp [h] at hl
        | cons x v =>
          have hx : x ∈ M := hp.mem_iff.mp (by simp)
          simp only [matchesAt, Bool.and_eq_true, beq_iff_eq] at hw
          exact ⟨x, hx, hw.1, v, ⟨(hp.trans (List.perm_cons_erase hx)).cons_inv, hw.2⟩, rfl⟩
      · rintro ⟨x, hx, he, v, ⟨hp, hv⟩, rfl⟩
        exact ⟨(hp.cons x).trans (List.perm_cons_erase hx).symm, by simp [matchesAt, he, hv]⟩
    have hd : (↑M.toFinset : Set ℤ).PairwiseDisjoint group := by
      intro x _ y _ hxy
      apply Finset.disjoint_left.mpr
      intro w hx hy
      obtain ⟨v, _, rfl⟩ := ((mem x w).mp hx).2
      obtain ⟨u, _, hu⟩ := ((mem y _).mp hy).2
      exact hxy (List.cons.inj hu).1.symm
    rw [splitWords, Finset.card_biUnion hd, score]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [group]
    split
    · rw [Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]
      exact ih _ _ _ (by rw [List.length_erase_of_mem (List.mem_toFinset.mp hx), h]; rfl)
    · rfl

private lemma count (M : List ℤ) (S : Finset ℕ) :
    beta M S = score S 0 none M M.length :=
  countWords S 0 none M _ rfl

end OMA.S_mo_448180_c2

open OMA.S_mo_448180_c2

theorem OMA.solution : type_of% @OMA.S_mo_448180_c2.main := by
  constructor
  · intro M S
    simp only [winners, Finset.mem_filter, Finset.mem_powerset, count]
    constructor
    · rintro ⟨hs, he⟩
      refine ⟨hs, fun T ht => ?_⟩
      rw [he]
      exact Finset.le_sup (f := fun U => score U 0 none M M.length) (Finset.mem_powerset.mpr ht)
    · rintro ⟨hs, hm⟩
      exact ⟨hs, le_antisymm (Finset.le_sup (f := fun U => score U 0 none M M.length) (Finset.mem_powerset.mpr hs))
        (Finset.sup_le fun T ht => hm T (Finset.mem_powerset.mp ht))⟩
  · refine ⟨[0,0,0,0,1], ∅, Finset.empty_subset _, ?_⟩
    intro T ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> rw [count, count] <;> decide
