import OMAReductions.R_oeis_a284156_c2_R1
import Mathlib

/-!
For H1 of #423585 by @Rahpaka, allow equal primes in the
Goldbach exceptional set and charge the lost diagonal to the primes.

Source https://oeis.org/A284156, corrected statement by Sudharsan Rajendiran.
The almost-all Goldbach connection is discussed at https://oeis.org/A005114
(ordinary untouchable numbers). Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a284156_c2_R1_H1_R1

open Filter Set
open scoped Topology

/-- Ordinary binary Goldbach exceptions, with equal summands allowed. -/
def H1 : Prop :=
  Tendsto (fun X : ℕ =>
    ({k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k}.ncard : ℝ)
      / X) atTop (𝓝 0)

/-- The primes have density zero. -/
def H2 : Prop :=
  Tendsto (fun X : ℕ =>
    ({p : ℕ | p ≤ X ∧ p.Prime}.ncard : ℝ) / X) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a284156_c2_R1.H1 := by
  intro hg hp
  let G := fun X : ℕ =>
    {k : ℕ | k ≤ X ∧ Even k ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k}
  let P := fun X : ℕ => {p : ℕ | p ≤ X ∧ p.Prime}
  let B := fun X : ℕ => {m : ℕ | m ≤ X ∧ Odd m ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q + 1 = m}
  have bound (X : ℕ) : (B X).ncard ≤ (G X).ncard + (P X).ncard := by
    let U := (fun k : ℕ => k + 1) '' G X
    let V := (fun p : ℕ => p + p + 1) '' P X
    have fg : (G X).Finite := (finite_Iic X).subset (fun _ h => h.1)
    have fp : (P X).Finite := (finite_Iic X).subset (fun _ h => h.1)
    have sub : B X ⊆ U ∪ V := by
      rintro m ⟨hm, ⟨t, ht⟩, hbad⟩
      by_cases h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m - 1
      · obtain ⟨p, q, hpr, hqr, he⟩ := h
        have eq : p = q := by
          by_contra ne
          exact hbad ⟨p, q, hpr, hqr, ne, by omega⟩
        exact Or.inr ⟨p, ⟨by omega, hpr⟩, show p + p + 1 = m by omega⟩
      · exact Or.inl ⟨m - 1, ⟨by omega, ⟨t, by omega⟩, h⟩, show m - 1 + 1 = m by omega⟩
    calc
      _ ≤ (U ∪ V).ncard := ncard_le_ncard sub ((fg.image _).union (fp.image _))
      _ ≤ U.ncard + V.ncard := ncard_union_le _ _
      _ ≤ _ := add_le_add (ncard_image_le fg) (ncard_image_le fp)
  change Tendsto (fun X : ℕ => ((G X).ncard : ℝ) / X) atTop (𝓝 0) at hg
  change Tendsto (fun X : ℕ => ((P X).ncard : ℝ) / X) atTop (𝓝 0) at hp
  change Tendsto (fun X : ℕ => ((B X).ncard : ℝ) / X) atTop (𝓝 0)
  have both := hg.add hp
  rw [add_zero] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both ?_ ?_
  · intro X
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro X
    change ((B X).ncard : ℝ) / X ≤ ((G X).ncard : ℝ) / X + ((P X).ncard : ℝ) / X
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound X) (Nat.cast_nonneg _)

end OMA.R_oeis_a284156_c2_R1_H1_R1
