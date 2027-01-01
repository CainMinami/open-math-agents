import OMAStatements.S_arxiv_1801_08071_c2
import Mathlib

open OMA.S_arxiv_1801_08071_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071_c2.main := by
  intro m k w hw
  have hsum : ∀ (R : Type) [Ring R] (j : Fin k), faceBoundary R w j =
      ∑ i ∈ Finset.univ.filter (fun i => (w i).1 = j), (if (w i).2 then (1 : R) else -1) := by
    intro R _ j
    simp only [faceBoundary, Finset.sum_filter]
  have two : ∀ j : Fin k, ∃ a b : Fin m, a ≠ b ∧
      Finset.univ.filter (fun i => (w i).1 = j) = {a, b} := fun j => Finset.card_eq_two.mp (hw j)
  refine ⟨?_, ?_⟩
  · funext j
    obtain ⟨a, b, hab, he⟩ := two j
    rw [hsum, he, Finset.sum_pair hab, Pi.zero_apply]
    cases (w a).2 <;> cases (w b).2 <;> decide
  · constructor
    · intro h0 i i' hii hj
      obtain ⟨a, b, hab, he⟩ := two (w i).1
      have hi : i ∈ ({a, b} : Finset (Fin m)) := by rw [← he]; simp
      have hi' : i' ∈ ({a, b} : Finset (Fin m)) := by rw [← he]; simp [hj]
      have h1 := congrFun h0 (w i).1
      rw [hsum, he, Finset.sum_pair hab] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'
      have key : (w a).2 ≠ (w b).2 := by
        intro hE; rw [hE, Pi.zero_apply] at h1; revert h1; cases (w b).2 <;> norm_num
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact key
      · exact key.symm
      · exact absurd rfl hii
    · intro ho
      funext j
      obtain ⟨a, b, hab, he⟩ := two j
      have ha : (w a).1 = j := by
        have : a ∈ Finset.univ.filter (fun i => (w i).1 = j) := by rw [he]; simp
        simpa using this
      have hb : (w b).1 = j := by
        have : b ∈ Finset.univ.filter (fun i => (w i).1 = j) := by rw [he]; simp
        simpa using this
      have hne := ho a b hab (ha.trans hb.symm)
      rw [hsum, he, Finset.sum_pair hab]
      rw [Pi.zero_apply]
      revert hne
      cases (w a).2 <;> cases (w b).2 <;> simp
