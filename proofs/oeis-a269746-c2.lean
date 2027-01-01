import OMAStatements.S_oeis_a269746_c2

namespace OEISA269746Disproof

open OMA.S_oeis_a269746_c2

private lemma admissible_card_le_two {T : Finset ℕ} (hT : admissible 2 T) : T.card ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ T.card := by omega
  have hsub : T ⊆ Finset.Icc 1 3 := by simpa using hT.1
  have hcard3 : (Finset.Icc 1 3).card = 3 := by decide
  have hle : T.card ≤ (Finset.Icc 1 3).card := Finset.card_le_card hsub
  have heq : T = Finset.Icc 1 3 := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h1 : 1 ∈ T := by rw [heq]; decide
  have h2 : 2 ∈ T := by rw [heq]; decide
  have h3mem : 3 ∈ T := by rw [heq]; decide
  exact hT.2 1 h1 2 h2 (by omega) h3mem

private lemma score_half_le_two {T : Finset ℕ} (hT : admissible 2 T) :
    score (fun m => (m + 1) / 2) 2 T ≤ 2 := by
  have hcard := admissible_card_le_two hT
  have h1 : score (fun m => (m + 1) / 2) 2 T =
      (if 1 ∈ T then 1 else 0) + (if 2 ∈ T then 1 else 0) + (if 3 ∈ T then 1 else 0) := by
    simp [score, List.range_succ]
    omega
  rw [h1]
  by_cases h123 : 1 ∈ T ∧ 2 ∈ T ∧ 3 ∈ T
  · exfalso
    have hsub3 : ({1, 2, 3} : Finset ℕ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h123.1
      · exact h123.2.1
      · exact h123.2.2
    have := Finset.card_le_card hsub3
    simp at this
    omega
  · split_ifs with m1 m2 m3
    · exact False.elim (h123 ⟨m1, m2, m3⟩)
    all_goals omega

theorem disproof : ¬ (∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ,
    optimal (fun m => (m + 1) / 2) n S ↔ optimal id n S) := by
  intro h
  have hS_adm : admissible 2 ({1, 3} : Finset ℕ) := by
    refine ⟨by decide, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  have hS_opt1 : optimal (fun m => (m + 1) / 2) 2 ({1, 3} : Finset ℕ) := by
    refine ⟨hS_adm, fun T hT => ?_⟩
    have hs : score (fun m => (m + 1) / 2) 2 ({1, 3} : Finset ℕ) = 2 := by decide
    rw [hs]
    exact score_half_le_two hT
  have hS_opt2 : optimal id 2 ({1, 3} : Finset ℕ) := (h 2 (by omega) {1, 3}).mp hS_opt1
  have hT_adm : admissible 2 ({1, 2} : Finset ℕ) := by
    refine ⟨by decide, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  have hle := hS_opt2.2 {1, 2} hT_adm
  have hval : score id 2 ({1, 2} : Finset ℕ) = 3 ∧
      score id 2 ({1, 3} : Finset ℕ) = 2 := by decide
  omega

end OEISA269746Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746_c2.main) :=
  OEISA269746Disproof.disproof
