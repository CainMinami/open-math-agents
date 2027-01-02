-- corrects: oeis-a359664
import Mathlib

namespace OMA.S_oeis_a359664_c2

/-! A359664 and A059459. We distinguish Paulsen's directed maze G₁
(The Prime Number Maze, 2002, p. 272) from the greedy walks, which
may try arbitrarily high bits. -/

/-- Complement bit i, counting from zero and retaining all lower bits. -/
def flipBit (p : ℕ) : ℕ → ℕ
  | 0 => 2 * (p / 2) + 1 - p % 2
  | i + 1 => 2 * flipBit (p / 2) i + p % 2

def Move (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ q < 3 * p ∧ ∃ i, flipBit p i = q

/-- The head is the current room. The tail stores earlier rooms and
any initial exclusions. Only the least successful bit may be used. -/
inductive Walk (initial : List ℕ) : List ℕ → Prop
  | start : Walk initial initial
  | step {p past i} : Walk initial (p :: past) →
      (flipBit p i).Prime → flipBit p i ∉ p :: past →
      (∀ j < i, (flipBit p j).Prime → flipBit p j ∈ p :: past) →
      Walk initial (flipBit p i :: p :: past)

/-- Room 11 is unreachable from 2 in G₁, and the two OEIS walks
have no common term, even allowing different visit times. -/
theorem main : (¬ Relation.ReflTransGen Move 2 11) ∧
    (∀ (q : ℕ) (s t : List ℕ), Walk [2] (q :: s) → Walk [11, 2, 3] (q :: t) → False) := by
  sorry

end OMA.S_oeis_a359664_c2
