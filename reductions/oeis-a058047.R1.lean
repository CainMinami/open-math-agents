import OMAStatements.S_oeis_a058047
import Mathlib

/-!
# Reduction oeis-a058047.R1 of the generalized Collatz conjecture in A058047

Split at `N = 100`. `H1` is the finite range `2 ≤ N ≤ 100`; it is proved below as `H1_holds` by
strong induction: for each listed `P` and each `2 ≤ N ≤ 100` the kernel finds `0 < j < 92` with
`1 ≤ gc P ^[j] N < N` (the largest stopping time needed is `91`, for `P = 3`). `H2` is the open
tail `100 < N`.
-/

namespace OMA.R_oeis_a058047_R1

open OMA.S_oeis_a058047

/-- Every orbit started at `2 ≤ N ≤ 100` reaches `1`. -/
def H1 : Prop :=
  ∀ p ∈ ({3, 5, 7, 29, 41, 79} : Finset ℕ),
    ∀ N : ℕ, 2 ≤ N → N ≤ 100 → ∃ k : ℕ, Nat.iterate (gc p) k N = 1

/-- Every orbit started at `100 < N` reaches `1`. -/
def H2 : Prop :=
  ∀ p ∈ ({3, 5, 7, 29, 41, 79} : Finset ℕ),
    ∀ N : ℕ, 100 < N → ∃ k : ℕ, Nat.iterate (gc p) k N = 1

theorem table : ∀ p ∈ ({3, 5, 7, 29, 41, 79} : Finset ℕ), ∀ N < 101, N ≤ 1 ∨
    ∃ j < 92, 0 < j ∧ 1 ≤ Nat.iterate (gc p) j N ∧ Nat.iterate (gc p) j N < N := by
  decide +kernel

theorem H1_holds : H1 := by
  intro p hp N h2 h100
  suffices h : ∀ N : ℕ, 1 ≤ N → N ≤ 100 → ∃ k : ℕ, Nat.iterate (gc p) k N = 1 from
    h N (by omega) h100
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h1 h100
    by_cases hN : N = 1
    · exact ⟨0, by simp [hN]⟩
    rcases table p hp N (by omega) with h | ⟨j, -, -, hm1, hmN⟩
    · omega
    · obtain ⟨k, hk⟩ := ih _ hmN hm1 (by omega)
      exact ⟨k + j, by rw [Function.iterate_add_apply, hk]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058047.main := by
  intro h1 h2 p hp N hN
  by_cases h : N ≤ 100
  · exact h1 p hp N hN h
  · exact h2 p hp N (by omega)

end OMA.R_oeis_a058047_R1
