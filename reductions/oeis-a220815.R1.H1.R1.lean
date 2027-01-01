import OMAReductions.R_oeis_a220815_R1
import Mathlib

/-!
For H1 of #424114 by @PythonProgrammer77, first sieve to the
cube root. Each further loss costs at least one divisor incidence
in the intervening band. The incidence count uses all divisors
of each survivor in the band, with no primality test on them.

Source https://oeis.org/A220815. Statement by @stoyanov-x.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a220815_R1_H1_R1

open Finset

private lemma cover {α : Type} (box : Finset α) (m : α → ℕ)
    (hne : ∀ i, m i ≠ 0) :
    let R := box.filter fun i => m i < (m i).minFac ^ 3
    R.card ≤ (box.filter fun i => m i ^ 4 < (m i).minFac ^ 9).card +
      ∑ i ∈ R, ((m i).divisors.filter fun d => m i < d^3 ∧ d^9 ≤ m i ^ 4).card := by
  intro R
  let G := fun i => m i ^ 4 < (m i).minFac ^ 9
  let _ : DecidablePred G := fun i => inferInstanceAs (Decidable (m i ^ 4 < (m i).minFac ^ 9))
  let L := fun i => ((m i).divisors.filter fun d => m i < d^3 ∧ d^9 ≤ m i ^ 4).card
  calc
    R.card = ∑ _i ∈ R, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ R, ((if G i then 1 else 0) + L i) := by
      apply sum_le_sum
      intro i hi
      by_cases good : G i
      · simp [good]
      rw [if_neg good, zero_add]
      apply card_pos.mpr
      refine ⟨(m i).minFac, mem_filter.mpr ⟨?_, (mem_filter.mp hi).2, ?_⟩⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, hne i⟩
      · exact le_of_not_gt good
    _ = (R.filter G).card + ∑ i ∈ R, L i := by
      rw [sum_add_distrib, card_filter]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      apply card_le_card
      intro i hi
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp h.1).1, h.2⟩

private lemma combine (n r g l : ℕ) (hs : 2*n^2 < 3*r)
    (hl : 2*l ≤ r) (hc : r ≤ g + l) : n^2 < 3*g := by
  omega

/-- A lower estimate after the initial sieve, in arbitrarily large boxes. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    let box := range N ×ˢ (range N ×ˢ range N)
    let m := fun i : ℕ × ℕ × ℕ => (2 : ℕ)^(N+i.1) * 3^(N+i.2.1) * 5^(N+i.2.2) + 1
    let R := box.filter fun i => m i < (m i).minFac ^ 3
    2 * N^2 < 3 * R.card

/-- Eventually at most one intermediate divisor per two survivors on average. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    let box := range N ×ˢ (range N ×ˢ range N)
    let m := fun i : ℕ × ℕ × ℕ => (2 : ℕ)^(N+i.1) * 3^(N+i.2.1) * 5^(N+i.2.2) + 1
    let R := box.filter fun i => m i < (m i).minFac ^ 3
    2 * (∑ i ∈ R, ((m i).divisors.filter fun d => m i < d^3 ∧ d^9 ≤ m i ^ 4).card)
      ≤ R.card

theorem main : H1 → H2 → OMA.R_oeis_a220815_R1.H1 := by
  rintro h ⟨K,hK⟩ B
  obtain ⟨N,hN,hs⟩ := h (max B K)
  refine ⟨N, by omega, ?_⟩
  let box := range N ×ˢ (range N ×ˢ range N)
  let m := fun i : ℕ × ℕ × ℕ => (2 : ℕ)^(N+i.1) * 3^(N+i.2.1) * 5^(N+i.2.2) + 1
  have hc := cover box m (fun i => Nat.succ_ne_zero _)
  have hl := hK N (by omega)
  change N^2 < 3 * (box.filter fun i => m i ^ 4 < (m i).minFac ^ 9).card
  let R := box.filter fun i => m i < (m i).minFac ^ 3
  exact combine N R.card (box.filter fun i => m i ^ 4 < (m i).minFac ^ 9).card
    (∑ i ∈ R, ((m i).divisors.filter fun d => m i < d^3 ∧ d^9 ≤ m i ^ 4).card)
    hs hl hc

end OMA.R_oeis_a220815_R1_H1_R1
