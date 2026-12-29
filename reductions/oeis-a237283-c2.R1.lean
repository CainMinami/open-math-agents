import OMAStatements.S_oeis_a237283_c2
import Mathlib

/-!
# Reduction R1 for oeis-a237283-c2

Credit: @svengeboers

Separates the uniqueness of the 1-indexed consecutive-prime enumeration starting at
`f 1 = 2` (`H1`) from the `Nat.nth`-free, `prime`-free infinitude core (`H2`).
-/

namespace OMA.R_oeis_a237283_c2_R1

open OMA.S_oeis_a237283_c2

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 1 = 2 →
    (∀ j : ℕ, 1 ≤ j → (f j).Prime ∧ f j < f (j + 1) ∧ ∀ r : ℕ, f j < r → r < f (j + 1) → ¬ r.Prime) →
    ∀ j : ℕ, 1 ≤ j → f j = prime j

def H2 : Prop :=
  ∃ f : ℕ → ℕ, f 1 = 2 ∧
    (∀ j : ℕ, 1 ≤ j → (f j).Prime ∧ f j < f (j + 1) ∧ ∀ r : ℕ, f j < r → r < f (j + 1) → ¬ r.Prime) ∧
    Set.Infinite {p : ℕ | p.Prime ∧ (f (f p) + 2).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237283_c2.main := by
  intro h1 h2
  rcases h2 with ⟨f, hf1, hfstep, hinf⟩
  have hfeq : ∀ j : ℕ, 1 ≤ j → f j = prime j := h1 f hf1 hfstep
  have hset : {p : ℕ | p.Prime ∧ (f (f p) + 2).Prime} =
      {p : ℕ | p.Prime ∧ (prime (prime p) + 2).Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hff⟩
      have hp1 : 1 ≤ p := hp.one_le
      have hfp1 : 1 ≤ f p := (hfstep p hp1).1.one_le
      rw [hfeq (f p) hfp1, hfeq p hp1] at hff
      exact ⟨hp, hff⟩
    · rintro ⟨hp, hpp⟩
      have hp1 : 1 ≤ p := hp.one_le
      have hfp1 : 1 ≤ f p := (hfstep p hp1).1.one_le
      rw [← hfeq p hp1, ← hfeq (f p) hfp1] at hpp
      exact ⟨hp, hpp⟩
  rw [← hset]
  exact hinf

end OMA.R_oeis_a237283_c2_R1
