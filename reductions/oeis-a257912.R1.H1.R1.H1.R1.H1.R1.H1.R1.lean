import OMAReductions.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1

import Mathlib

/-!
# Covering intervals of differences by counting visits and jumps

Suppose a positive shift h has not been used. Every launch from x with
a rise at least h requires an earlier visit to x+h. Distinct launches
give distinct earlier visits. A single excess of launches over visits
in two intervals thus certifies every shift between their offsets.

The first 32 differences can be checked for all initial differences
by the finite transition test. The remaining condition compares the
two marginal counts at scale k, covering shifts 4k-3 through 4k.
-/

namespace OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a257912
open scoped Classical

/-- An excess of long jumps starting inside one interval over visits to
its translates forces a whole interval of differences to be present. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (N L U r s : ℕ),
    ((Icc 1 (N-1)).filter (fun j => L+r ≤ aSeq a d j ∧ aSeq a d j ≤ U+s)).card <
    ((Icc 1 N).filter (fun i => L ≤ aSeq a d i ∧ aSeq a d i ≤ U ∧
      aSeq a d i + s ≤ aSeq a d (i+1))).card →
    ∀ h : ℕ, 0 < h → r ≤ h → h ≤ s →
      ∃ j, 1 ≤ j ∧ j ≤ N+1 ∧ dSeq a d j = (h:ℤ)

/-- A uniform bound on first occurrences for small positive differences. -/
def H2 : Prop :=
  ∀ a : ℕ, a ≤ 75 → ∀ d : ℤ, 0 ≤ d → ∀ h : ℕ, 0 < h → h ≤ 32 →
    ∃ j, 1 ≤ j ∧ j ≤ 73 ∧ dSeq a d j = (h:ℤ)

/-- Count long jumps in a wide interval of starting values, and all
visits in the union of its four translates. -/
def H3 : Prop :=
  ∀ a : ℕ, a ≤ 75 → ∀ d : ℤ, 0 ≤ d → ∀ k : ℕ, 9 ≤ k →
    ∃ L U : ℕ, L + 2*k ≤ U ∧ U ≤ 11*k ∧
      ((Icc 1 (12*k-1)).filter (fun j =>
        L+(4*k-3) ≤ aSeq a d j ∧ aSeq a d j ≤ U+4*k)).card <
      ((Icc 1 (12*k)).filter (fun i => L ≤ aSeq a d i ∧ aSeq a d i ≤ U ∧
        aSeq a d i + 4*k ≤ aSeq a d (i+1))).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro cover small hist a ha d hd h hp
  obtain ⟨j,hj,he⟩ : ∃ j, 1 ≤ j ∧ dSeq a d j = (h.toNat:ℤ) := by
    by_cases hl : h.toNat ≤ 32
    · obtain ⟨j,hj,_,he⟩ := small a ha d hd h.toNat (by omega) hl
      exact ⟨j,hj,he⟩
    let k := (h.toNat + 3)/4
    obtain ⟨L,U,_,_,gap⟩ := hist a ha d hd k (by unfold k; omega)
    obtain ⟨j,hj,_,he⟩ := cover a d (12*k) L U (4*k-3) (4*k) gap h.toNat
      (by omega) (by unfold k; omega) (by unfold k; omega)
    exact ⟨j,hj,he⟩
  exact ⟨j,hj,by omega⟩

end OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H1_R1_H1_R1

