-- corrects: oeis-a232248
import Mathlib

/-!
OEIS A232248, Michel Marcus's conjecture of July 19, 2019.
https://oeis.org/A232248
We use the experiment in companion entry A232193 and the published
upper bound n, with A232248 indexed from 1 and both summands' sequences
indexed from 0.
-/
namespace OMA.S_oeis_a232248_c2
open Finset

/-- The first n iterates starting at x exhaust its cycle, whose length
is at most n. Taking the image removes duplicate cycles and retains
singleton cycles of fixed points. -/
def cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  univ.image fun x => (range n).image fun i => (σ ^ i) x

/-- Uniform choice of a cycle after fixing the permutation. -/
def meanLength {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℚ :=
  (∑ C ∈ cycles σ, (C.card : ℚ)) / (cycles σ).card

/-- Uniform choice of permutation, then uniform choice among its cycles. -/
noncomputable def expected (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), meanLength σ) / Fintype.card (Equiv.Perm (Fin n))

/-- A002657 via the unsigned Stirling expansion of the integral
of the rising factorial from 0 to 1. -/
def a002657 (k : ℕ) : ℤ :=
  (∑ j ∈ range (k+1), (k.stirlingFirst j : ℚ) / (j+1)).num

/-- A091137, the Hirzebruch numbers. -/
def a091137 (k : ℕ) : ℕ :=
  ∏ p ∈ (range (k+2)).filter Nat.Prime, p^(k/(p-1))

def proposed (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (a002657 k : ℚ) / a091137 k

theorem main : ∀ n : ℕ, 0 < n → (expected n).den = (proposed n).den := by sorry

end OMA.S_oeis_a232248_c2
