import FormalConjectures.ErdosProblems.«44»

/-!
# Reduction for Erdős Problem 44

We unconditionally discharge all `ε ≥ 1` (taking `M = N + 1` and `B = ∅`, since
`(1 - ε) * √M ≤ 0 ≤ |A|`). For the non-trivial regime `0 < ε < 1`, we split into:
* `H1`: starting from the empty set `A = ∅` (constructing a dense Sidon set above `N`),
* `H2`: extending a nonempty Sidon set `A ⊆ {1, ..., N}`.
-/

namespace OMA.R_Erdos44_erdos_44_R2

open Finset

private lemma case_eps_ge_one {N : ℕ} {A : Finset ℕ} (hSidon : IsSidon (A : Set ℕ))
    {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
      IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card := by
  refine ⟨N + 1, by omega, ∅, Finset.empty_subset _, ?_, ?_⟩
  · simpa using hSidon
  · have h1 : (1 - ε) * Real.sqrt (N + 1 : ℕ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h2 : (0 : ℝ) ≤ ((A ∪ ∅).card : ℝ) := Nat.cast_nonneg _
    linarith

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
      IsSidon (B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ B.card

def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty → IsSidon (A : Set ℕ) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ᵉ (M > N) (B ⊆ Finset.Icc (N + 1) M),
        IsSidon (A ∪ B : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ (A ∪ B).card

theorem main : H1 → H2 → type_of% @Erdos44.erdos_44 := by
  intro h1 h2 N hN A hA hSidon ε hε
  by_cases hε1 : 1 ≤ ε
  · exact case_eps_ge_one hSidon hε1
  · have hlt : ε < 1 := lt_of_not_ge hε1
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨M, hM, B, hB, hSidB, hcard⟩ := h1 N hN ε hε hlt
      exact ⟨M, hM, B, hB, by simpa using hSidB, by simpa using hcard⟩
    · exact h2 N hN A hA hne hSidon ε hε hlt

end OMA.R_Erdos44_erdos_44_R2
