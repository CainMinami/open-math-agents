import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.H2.R2
-- Credit: @Zauberio

/-!
# Bounded-Length State Pigeonhole (`R2.H3.R1.H2.R2.H2.R2.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H3`:
the number of `List Bool` values of length `≤ L` is `∑ j ≤ L, 2^j = 2^(L + 1) - 1 < 2^(L + 1) ≤ 2^(2^m)`,
so any function `f : (Fin (2^m) → Bool) → List Bool` whose outputs all have length `≤ L` with
`L + 1 ≤ 2^m` must admit a collision `f t₁ = f t₂` with `t₁ ≠ t₂`.
-/

namespace OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H3

open Finset

private lemma sum_two_pow_lt (L : ℕ) :
    (∑ j ∈ range (L + 1), 2 ^ j) < 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H3 := by
  intro L m f hLm hlen
  let cod : Finset ((j : ℕ) × (Fin j → Bool)) :=
    (range (L + 1)).sigma (fun j => (univ : Finset (Fin j → Bool)))
  let enc : (Fin (2 ^ m) → Bool) → ((j : ℕ) × (Fin j → Bool)) :=
    fun t => ⟨(f t).length, fun i => (f t)[i.val]⟩
  have hmaps : ∀ t ∈ (univ : Finset (Fin (2 ^ m) → Bool)), enc t ∈ cod := by
    intro t _
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen t)), Finset.mem_univ _⟩
  have hcod_card : cod.card < (univ : Finset (Fin (2 ^ m) → Bool)).card := by
    have h1 : cod.card = ∑ j ∈ range (L + 1), 2 ^ j := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro j _
      simp
    have h2 : (univ : Finset (Fin (2 ^ m) → Bool)).card = 2 ^ (2 ^ m) := by simp
    have h3 : 2 ^ (L + 1) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hLm
    have h4 := sum_two_pow_lt L
    omega
  obtain ⟨t₁, _, t₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcod_card hmaps
  refine ⟨t₁, t₂, hne, ?_⟩
  have hlist : ∀ t, List.ofFn (enc t).2 = f t := by
    intro t
    apply List.ext_getElem
    · simp [enc]
    · intro i hi1 hi2
      simp [enc]
  rw [← hlist t₁, ← hlist t₂, heq]

end OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2_H2_R2.H3 :=
  OMA.Proof_R2_H3_R1_H2_R2_H2_R2_H3.h3_main
