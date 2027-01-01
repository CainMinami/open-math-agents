import OMAStatements.S_oeis_a262707

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A262707, conjecture of Zhi-Wei Sun.
-- Desk note #1837236 suggests looking for square values of π(m²).
-- Switch to the inverse problem. Take the gap after the prime of
-- one-based rank (i+2)² and measure it on the square-root scale.
-- Its length minus the change of fractional parts counts crossings.

namespace OMA.R_oeis_a262707_R1

open Finset

/-- A crossing in the square-root interval at rank j² gives a square count. -/
def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    ⌊Real.sqrt (Nat.nth Nat.Prime (j^2 - 1) : ℝ)⌋ <
      ⌊Real.sqrt (Nat.nth Nat.Prime (j^2) : ℝ)⌋ →
    ∃ m : ℕ, j ≤ m ∧ Nat.primeCounting (m^2) = j^2

/-- Divergence of total length. A prime upper bound of order j² log² j
at rank j² suffices, by rationalizing and using the gap lower bound 1. -/
def H2 : Prop :=
  let u := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2 - 1) : ℝ)
  let v := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2) : ℝ)
  ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < ∑ i ∈ range n, (v i - u i)

/-- The unresolved distribution estimate. On a cofinal subsequence,
the signed discrepancy consumes at most a fixed fraction of total length. -/
def H3 : Prop :=
  let u := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2 - 1) : ℝ)
  let v := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2) : ℝ)
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N,
    (∑ i ∈ range n, (Int.fract (v i) - Int.fract (u i))) ≤
      (1 - δ) * ∑ i ∈ range n, (v i - u i)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262707.main := by
  intro h₁ h₂ h₃
  let u := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2 - 1) : ℝ)
  let v := fun i : ℕ => Real.sqrt (Nat.nth Nat.Prime ((i+2)^2) : ℝ)
  let D := fun n => ∑ i ∈ range n, (v i - u i)
  let E := fun n => ∑ i ∈ range n, (Int.fract (v i) - Int.fract (u i))
  change ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < D n at h₂
  change ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, E n ≤ (1 - δ) * D n at h₃
  obtain ⟨δ, hδ, good⟩ := h₃
  have hits : ∀ B : ℕ, ∃ i ≥ B, ⌊u i⌋ < ⌊v i⌋ := by
    intro B
    by_contra! no
    have bound : ∀ n ≥ B, D n - E n ≤ D B - E B := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        have hf : (⌊v n⌋ : ℝ) ≤ (⌊u n⌋ : ℝ) := by exact_mod_cast no n hn
        have d : D (n+1) = D n + (v n - u n) := sum_range_succ _ _
        have e : E (n+1) = E n + (Int.fract (v n) - Int.fract (u n)) :=
          sum_range_succ _ _
        rw [d, e, Int.fract, Int.fract]
        linarith only [ih, hf]
    obtain ⟨N,hN⟩ := h₂ ((D B - E B) / δ)
    obtain ⟨n,hn,he⟩ := good (max N B)
    have h := (div_lt_iff₀ hδ).mp (hN n (le_of_max_le_left hn))
    linarith only [h, he, bound n (le_of_max_le_right hn)]
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨i,_,hi⟩ := hits 0
  obtain ⟨k,hk,ek⟩ := h₁ (i+2) (by omega) hi
  obtain ⟨j,hj,hf⟩ := hits (max B k)
  obtain ⟨m,hm,em⟩ := h₁ (j+2) (by omega) hf
  refine ⟨m, ⟨by omega, k, by omega, by omega, ?_⟩, by omega⟩
  rw [ek, em]
  exact ⟨(i+2)*(j+2), by ring⟩

end OMA.R_oeis_a262707_R1
