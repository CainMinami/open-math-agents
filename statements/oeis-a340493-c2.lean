-- corrects: oeis-a340493
import Mathlib

namespace OMA.S_oeis_a340493_c2

noncomputable section

abbrev Parts := Multiset ℕ

def p (n : ℕ) := Fintype.card (Nat.Partition n)

def area (n : ℕ) := p n * ∑ j ∈ Finset.range n, p j

def a (n : ℕ) := area n - area (n - 1)

def rows (n : ℕ) : Finset Parts :=
  Finset.univ.image (Nat.Partition.parts (n := n))

/-- A column with residual partition q has label n - q.sum. Padding q with
one 1 preserves its label at the next stage. Thus the new columns have
no 1 in q, giving the A336811 blocks indexed by partitions without ones. -/
def cols (n : ℕ) : Finset Parts := (Finset.range n).biUnion rows

def pad (q : Parts) : Parts := 1 ::ₘ q

def fresh (n : ℕ) := cols n \ (cols (n - 1)).image pad

/-- Multiplicity of k in row n of A336811, for 1 ≤ k ≤ n. -/
def block (n k : ℕ) := if n = k then p 0 else p (n-k) - p (n-k-1)

/-- A positive entry d occupies the cell (r,q) when removing a nonempty
block of d's from r leaves q. A cell with no entry is blank. -/
def entry (r q : Parts) (d : ℕ) : Prop :=
  ∃ i : ℕ, 0 < i ∧ r = q + Multiset.replicate i d

open scoped Classical in
def correspondence (n : ℕ) : Prop :=
  (∀ r ∈ rows n, ∀ q ∈ cols n, ∀ d e, entry r q d → entry r q e → d = e) ∧
  (∀ r ∈ rows n, ∀ d : ℕ, ((cols n).filter fun q => entry r q d).card = r.count d) ∧
  (∀ q ∈ cols n, ∀ d : ℕ, ((rows n).filter fun r => entry r q d).card =
    if d ∈ (n - q.sum).divisors then 1 else 0)

def cells (n : ℕ) := (rows n) ×ˢ (cols n)

def sectionCells (n : ℕ) :=
  cells n \ (cells (n - 1)).image (fun x => (pad x.1, pad x.2))

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ((fresh n).filter fun q => n - q.sum = k).card = block n k) ∧
      (∀ r ∈ rows (n - 1), ∀ q ∈ cols (n - 1), ∀ d,
        entry (pad r) (pad q) d ↔ entry r q d) ∧
      correspondence n ∧ a n = (sectionCells n).card := by sorry

end
end OMA.S_oeis_a340493_c2
