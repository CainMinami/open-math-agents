import OMAReductions.R_erdos_879_R1
import Mathlib.Tactic

open Filter

-- Reduction erdos-879.R1.H1.R1 of step erdos-879.R1.H1
-- Credit: @joseantoniovegaruiz2
-- Analytic part: families of admissible partner primes with a Hall condition and
-- a sum of cost budgets below n^(1+eps) - n.
-- Combinatorial part: Hall's theorem selects one distinct partner per prime.

namespace OMA.R_erdos_879_R1_H1_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ (C : ℕ → Finset ℕ) (B : ℕ → ℝ),
      (∀ p : ℕ, p.Prime → p * p < n →
        ∀ q ∈ C p,
          q.Prime ∧ p * q ≤ n ∧
          (q = p ∨ Nat.sqrt n < q) ∧
          (if q = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
            else (n : ℝ) + (p : ℝ) + (q : ℝ) - (p : ℝ) * (q : ℝ)) ≤ B p) ∧
      (∀ S : Finset ℕ,
        S ⊆ (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n) →
        S.card ≤ (S.biUnion C).card) ∧
      (∑ p ∈ (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n), B p)
        < (n : ℝ) ^ (1 + ε) - (n : ℝ)

def H2 : Prop :=
  ∀ (P : Finset ℕ) (C : ℕ → Finset ℕ),
    (∀ S : Finset ℕ, S ⊆ P → S.card ≤ (S.biUnion C).card) →
    ∃ f : ℕ → ℕ, (∀ p ∈ P, f p ∈ C p) ∧ Set.InjOn f (P : Set ℕ)

theorem main : H1 → H2 → OMA.R_erdos_879_R1.H1 := by
  intro hAna hHall ε hε
  filter_upwards [hAna ε hε] with n hn
  rcases hn with ⟨C, B, hpoint, hHallC, hsumB⟩
  let P : Finset ℕ := (Nat.primesLE (Nat.sqrt n)).filter (fun p => p * p < n)
  have hPmem : ∀ p : ℕ, p ∈ P ↔ p.Prime ∧ p * p < n := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hsq⟩
      exact ⟨Nat.prime_of_mem_primesLE hpA, hsq⟩
    · rintro ⟨hprime, hsq⟩
      refine Finset.mem_filter.mpr ⟨?_, hsq⟩
      rw [Nat.mem_primesLE]
      exact ⟨Nat.le_sqrt.mpr (le_of_lt hsq), hprime⟩
  have hhallP : ∀ S : Finset ℕ, S ⊆ P → S.card ≤ (S.biUnion C).card := by
    simpa only [P] using hHallC
  rcases hHall P C hhallP with ⟨f, hf_mem, hf_inj⟩
  let q : ℕ → ℕ := fun p => if p ∈ P then f p else p
  have hq_mem : ∀ {p : ℕ}, p ∈ P → q p = f p := by
    intro p hp
    dsimp only [q]
    rw [if_pos hp]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro p hprime hsq
    have hpP : p ∈ P := (hPmem p).mpr ⟨hprime, hsq⟩
    have hqeq : q p = f p := hq_mem hpP
    rcases hpoint p hprime hsq (f p) (hf_mem p hpP) with
      ⟨hf_prime, hf_le, hf_choice, hf_cost⟩
    exact ⟨by simpa only [hqeq] using hf_prime,
      by simpa only [hqeq] using hf_le,
      by simpa only [hqeq] using hf_choice⟩
  · intro p p' hprime hsq hprime' hsq' hqeq
    have hpP : p ∈ P := (hPmem p).mpr ⟨hprime, hsq⟩
    have hp'P : p' ∈ P := (hPmem p').mpr ⟨hprime', hsq'⟩
    have heq : f p = f p' := by
      have h1 : q p = f p := hq_mem hpP
      have h2 : q p' = f p' := hq_mem hp'P
      rw [h1, h2] at hqeq
      exact hqeq
    exact hf_inj hpP hp'P heq
  · have hle :
        (∑ p ∈ P,
          (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
            else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ))) ≤
        ∑ p ∈ P, B p := by
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpA, hsq⟩
      have hprime : p.Prime := Nat.prime_of_mem_primesLE hpA
      have hqeq : q p = f p := hq_mem hp
      have hcost := (hpoint p hprime hsq (f p) (hf_mem p hp)).2.2.2
      simpa only [hqeq] using hcost
    have hlt :
        (∑ p ∈ P,
          (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
            else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ))) <
        (n : ℝ) ^ (1 + ε) - (n : ℝ) :=
      lt_of_le_of_lt hle (by simpa only [P] using hsumB)
    change (n : ℝ) + (∑ p ∈ P,
      (if q p = p then (n : ℝ) + (p : ℝ) - (p : ℝ) * (p : ℝ)
        else (n : ℝ) + (p : ℝ) + (q p : ℝ) - (p : ℝ) * (q p : ℝ))) <
      (n : ℝ) ^ (1 + ε)
    linarith

end OMA.R_erdos_879_R1_H1_R1
