-- corrects: mo-260350
import Mathlib

/-!
Exact threshold by vertex deletion. At each available vertex either discard it
or count it and delete all its neighbours in both directions. The second
branch of the theorem certifies sharpness, including the case k = 1.
-/

namespace OMA.S_mo_260350_c2

variable {p : ℕ} [NeZero p]

def multiples (k : ℕ) (x : ZMod p) : Finset (ZMod p) :=
  (Finset.Icc 1 k).image fun (j : ℕ) => (j : ZMod p) * x

def remaining (k : ℕ) (x : ZMod p) (A : Finset (ZMod p)) :=
  (A.erase x).filter fun y => y ∉ multiples k x ∧ x ∉ multiples k y

def count (k : ℕ) : List (ZMod p) → Finset (ZMod p) → ℕ
  | [], _ => 0
  | x :: xs, A =>
    if x ∈ A then
      max (count k xs (A.erase x)) (count k xs (remaining k x A) + 1)
    else count k xs A

def threshold (p k : ℕ) [NeZero p] : ℕ :=
  count k ((List.range p).map fun (i : ℕ) => (i : ZMod p)) (Finset.univ.erase 0) + 1

def HasPair (k : ℕ) (S : Finset (ZMod p)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y = (j : ZMod p) * x

theorem main :
    ∀ (p k : ℕ) [NeZero p], p.Prime → 1 ≤ k → k < p →
      (∀ S : Finset (ZMod p), 0 ∉ S → threshold p k ≤ S.card → HasPair k S) ∧
      (∃ S : Finset (ZMod p), 0 ∉ S ∧ S.card + 1 = threshold p k ∧ ¬ HasPair k S) := by
  sorry

end OMA.S_mo_260350_c2
