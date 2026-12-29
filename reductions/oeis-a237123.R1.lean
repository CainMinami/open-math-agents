import OMAStatements.S_oeis_a237123
import Mathlib

/-!
# Reduction R1 for oeis-a237123

Credit: @svengeboers

Splits Zhi-Wei Sun's A237123 conjecture into the concrete `k = 2` sum-of-two-totient-squares
case (`H1`, freed from `Fin 2`, `StrictMono`, and `∑`) and the `k ≥ 3` case (`H2`), while
eliminating the redundant `0 < s` condition via `max s 1`.
-/

namespace OMA.R_oeis_a237123_R1

open OMA.S_oeis_a237123

def H1 : Prop :=
  ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = n ∧
      (∃ u : ℕ, Nat.totient a = u ^ 2) ∧ (∃ v : ℕ, Nat.totient b = v ^ 2)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
    ∃ x : Fin k → ℕ, StrictMono x ∧ (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
      ∀ i, ∃ t : ℕ, Nat.totient (x i) = t ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237123.main := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨s, hs⟩ := h1
    refine ⟨max s 1, by omega, fun n hn => ?_⟩
    obtain ⟨a, b, ha, hab, hsum, hu, hv⟩ := hs n (le_trans (le_max_left s 1) hn)
    refine ⟨![a, b], ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp <;> omega
    · simp [Fin.sum_univ_two, hsum]
    · intro i
      fin_cases i
      · simpa using hu
      · simpa using hv
  · obtain ⟨s, hs⟩ := h2 k (by omega)
    exact ⟨max s 1, by omega, fun n hn => hs n (le_trans (le_max_left s 1) hn)⟩

end OMA.R_oeis_a237123_R1
