import OMAReductions.R_oeis_a291712_R1_H1_R1
import Mathlib

/-!
Count arrivals at y from rows which have not yet chosen the smaller x.
The parity rule that blocked x at such an arrival permits x one step
later. Thus if the edge from y to x is missing, all these arrivals
consume distinct successors in the interval from 1 to x-1. We may
also include any other arrivals with successors in that interval.
-/

namespace OMA.R_oeis_a291712_R1_H1_R1_H2_R2

open OMA.S_oeis_a291712

def H1 : Prop :=
  ∀ i : ℕ, 301 < i → a i < a (i+1) →
    let x := a i
    let y := a (i+1)
    (∀ j, (a (j+1),a (j+1+1)) ≠ (y,x)) →
    ∀ S : Finset ℕ, (∀ n ∈ S, a (n+1+1) = y ∧
      ((∀ i, i < n → (a (i+1),a (i+1+1)) ≠ (a (n+1),x)) ∨ a (n+1+1+1) < x)) → S.card < x

def H2 : Prop :=
  ∀ i : ℕ, 301 < i → a i < a (i+1) →
    let x := a i
    let y := a (i+1)
    ∃ S : Finset ℕ, x ≤ S.card ∧ ∀ n ∈ S, a (n+1+1) = y ∧
      ((∀ i, i < n → (a (i+1),a (i+1+1)) ≠ (a (n+1),x)) ∨ a (n+1+1+1) < x)

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1_H1_R1.H2 := by
  intro h1 h2 i hi hxy
  obtain ⟨S,hsize,hs⟩ := h2 i hi hxy
  by_contra miss
  refine (h1 i hi hxy ?_ S hs).not_ge hsize
  intro j heq
  obtain ⟨h,k⟩ := Prod.mk.inj heq
  exact miss ⟨j+1,by omega,h,k⟩

end OMA.R_oeis_a291712_R1_H1_R1_H2_R2
