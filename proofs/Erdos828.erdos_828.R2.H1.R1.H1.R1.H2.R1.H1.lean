import OMAReductions.R_Erdos828_erdos_828_R2_H1_R1_H1_R1_H2_R1

-- Credit: @SultanovIlnur
-- Source: https://www.erdosproblems.com/828
-- The five Fermat primes were used by @jacobtop-tcg in the earlier B ≤ 300 case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos828.erdos_828.R2.H1.R1.H1.R1.H1.lean (via LTS Wiki)

open scoped BigOperators

set_option maxRecDepth 4096 in
/-- For the first five Fermat primes, the product plus one is 2^32
    and the product of the predecessors is 2^31. -/
theorem OMA.fermat_bound_828 (B : ℕ) (hB : B < 65537) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧ (∃ p ∈ s, B < p) ∧
      (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1 := by
  refine ⟨{3, 5, 17, 257, 65537}, ?_, ⟨65537, by decide, hB⟩, 2, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> norm_num [Nat.odd_iff]
  · rfl

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro B _ hB
  exact OMA.fermat_bound_828 B (by omega)
