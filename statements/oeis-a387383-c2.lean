-- corrects: oeis-a387383
import Mathlib

namespace OMA.S_oeis_a387383_c2

/-- A066099 uses the reversed differences of the one-based set-bit
positions with zero prepended. Thus the partial sums are those positions
reflected about half the bit length, together with the full length.
For the empty composition this gives {0}. -/
def offsets (k : ℕ) : Finset ℕ :=
  insert 0 <| insert k.size (((Finset.range k.size).filter (fun i => k.testBit i)).image
    (fun i => k.size - (i + 1)))

def admissible (D : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ZMod q, ∀ d ∈ D, (d : ZMod q) ≠ r

def starts (D : Finset ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ d ∈ D, (p + d).Prime}

def A387383 : Set ℕ := {k | admissible (offsets k)}
def A387382 : Set ℕ := {k | (starts (offsets k)).Nonempty}

/-- Prime tuple conjecture for arbitrary finite patterns containing zero. -/
def primeTupleConjecture : Prop :=
  ∀ D : Finset ℕ, 0 ∈ D → admissible D → (starts D).Infinite

theorem main :
    (∀ k : ℕ, k ∉ A387383 → (starts (offsets k)).Finite) ∧
    (primeTupleConjecture →
      (∀ k : ℕ, (starts (offsets k)).Finite → k ∉ A387383) ∧
      A387383 ⊆ A387382) := by sorry

end OMA.S_oeis_a387383_c2
