import OMAReductions.R_mo_152946_R2_H2_R1_H2_R1

-- Step mo-152946.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-152946.R2.H2.R1.H2.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → (∀ p : ℕ, ∃ E : ℕ, ∀ k : ℕ, (f^[k] n).factorization p ≤ E) →     ∃ S : Finset ℕ, ∀ k : ℕ, (f^[k] n).primeFactors ⊆ S

-- The smaller-interval invariant in PR #369994 (@bigdegenenergy and
-- @wholien) suggested closing the starting interval under f.
open OMA.S_mo_152946 (f)

private def excursions : List ℕ :=
  [864, 1024, 1152, 2160, 2304, 2688, 5120, 6144, 11264]

private def trap (m : ℕ) : Prop := m ≤ 600 ∨ m ∈ excursions

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem preserved (m : ℕ) (h : trap m) : trap (f m) := by
  unfold trap at *
  rcases h with h | h
  · have table : ∀ i : Fin 601, f i.val ≤ 600 ∨ f i.val ∈ excursions := by
      decide +kernel
    exact table ⟨m, Nat.lt_succ_of_le h⟩
  · have table : ∀ i ∈ excursions, f i ≤ 600 ∨ f i ∈ excursions := by
      decide +kernel
    exact table m h

private theorem coverFactors (s : Finset ℕ) (m : ℕ) (hm : m ∈ s) :
    m.primeFactors ⊆ s.biUnion Nat.primeFactors := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨m, hm, hp⟩

theorem OMA.solution : OMA.R_mo_152946_R2_H2_R1_H2_R1.H1 := by
  intro n _ hn _
  let states := Finset.range 601 ∪ excursions.toFinset
  refine ⟨states.biUnion Nat.primeFactors, ?_⟩
  intro k
  have orbit : trap (f^[k] n) := by
    induction k with
    | zero => exact Or.inl hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact preserved _ ih
  have inside : f^[k] n ∈ states := by
    simp only [states, Finset.mem_union, Finset.mem_range, List.mem_toFinset]
    exact Or.imp_left Nat.lt_succ_of_le orbit
  exact coverFactors states (f^[k] n) inside
