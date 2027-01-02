import OMAStatements.S_mo_91373_c2

open OMA.S_mo_91373_c2

theorem OMA.solution : type_of% @OMA.S_mo_91373_c2.main := by
  classical
  intro ι V G size
  have criterion : Represents G ↔ ∃ r : Setoid ι, ∃ g : Quotient r → Finset V,
      (∀ i, g (Quotient.mk r i) ∈ G i) ∧
      Pairwise (fun a b => Disjoint (g a) (g b)) := by
    constructor
    · rintro ⟨f, hf, hd⟩
      refine ⟨Setoid.ker f, Quotient.lift f (fun _ _ h => h), hf, ?_⟩
      intro a b
      induction a using Quotient.inductionOn with
      | _ i =>
        induction b using Quotient.inductionOn with
        | _ j =>
          intro h
          exact (hd i j).resolve_left (fun he => h (Quotient.sound he))
    · rintro ⟨r, g, hg, hd⟩
      refine ⟨fun i => g (Quotient.mk r i), hg, fun i j => ?_⟩
      by_cases h : Quotient.mk r i = Quotient.mk r j
      · exact Or.inl (congrArg g h)
      · exact Or.inr (hd h)
  refine ⟨criterion, ?_⟩
  intro r inst avoid
  have build (s : Finset (Quotient r)) :
      ∃ g : Quotient r → Finset V,
        (∀ a ∈ s, ∀ i, Quotient.mk r i = a → g a ∈ G i) ∧
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (g a) (g b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨g, hg, hd⟩ := ih
      have bound : (s.biUnion g).card ≤ 2 * (Fintype.card (Quotient r) - 1) := by
        have small := Finset.card_le_univ (insert a s)
        rw [Finset.card_insert_of_notMem ha] at small
        calc
          _ ≤ ∑ b ∈ s, (g b).card := Finset.card_biUnion_le
          _ = ∑ _b ∈ s, 2 := by
            apply Finset.sum_congr rfl
            intro b hb
            obtain ⟨i, hi⟩ := Quotient.exists_rep b
            exact size i _ (hg b hb i hi)
          _ = s.card * 2 := by simp
          _ ≤ _ := by omega
      obtain ⟨e, he, hem⟩ := avoid a _ bound
      have sep (b) (hb : b ∈ s) : Disjoint e (g b) :=
        he.mono_right (Finset.subset_biUnion_of_mem g hb)
      refine ⟨Function.update g a e, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · simpa using hem
        · rw [Function.update_of_ne (show b ≠ a from fun h => ha (h ▸ hb))]
          exact hg b hb
      · intro b hb c hc h
        by_cases x : b = a
        · subst b
          rw [Function.update_self, Function.update_of_ne h.symm]
          exact sep c ((Finset.mem_insert.mp hc).resolve_left h.symm)
        rw [Function.update_of_ne x]
        have bs := (Finset.mem_insert.mp hb).resolve_left x
        by_cases y : c = a
        · subst c
          rw [Function.update_self]
          exact (sep b bs).symm
        rw [Function.update_of_ne y]
        exact hd b bs c ((Finset.mem_insert.mp hc).resolve_left y) h
  obtain ⟨g, hg, hd⟩ := build Finset.univ
  exact criterion.mpr ⟨r, g, fun i => hg _ (Finset.mem_univ _) i rfl,
    fun {a b} h => hd a (Finset.mem_univ _) b (Finset.mem_univ _) h⟩
