-- corrects: mo-438478
import Mathlib

/-!
# Characters of alternating groups
Source https://mathoverflow.net/questions/438478/characters-of-alternating-groups

The author asks what is special about three characters, without specifying the
property originally being investigated. Here is an independent characterization.
For 3 ≤ n ≤ 15 these are exactly the irreducible characters of Aₙ satisfying
both of the following conditions.
* They vanish on every element of order divisible by four.
* Some product of six disjoint transpositions has character value of absolute
  value a power of two.

The diagrams are 4-cores. No rim hook can be removed for a cycle of length
4, 8 or 12, which explains the vanishing. The second condition distinguishes
these examples from other 4-cores.

We use the ordinary character table in partition coordinates (James and Kerber,
The Representation Theory of the Symmetric Group, §§2.4, 2.5, 2.7).
Murnaghan–Nakayama gives the Sₙ row. Transpose labels restrict to the same
row on Aₙ. For a self-transpose diagram there are two constituents, each
taking half the restricted value on nonsplit classes. All evaluations here
are on nonsplit classes, since they are at the identity or involve even cycles.
No choice between the two constituents is required.
-/

namespace OMA.S_mo_438478_c2

def IsPartition (n : ℕ) (p : List ℕ) : Prop :=
  p.Pairwise (· ≥ ·) ∧ (∀ a ∈ p, 0 < a) ∧ p.sum = n

def transpose (p : List ℕ) : List ℕ :=
  (List.range (p.headD 0)).map fun j => (p.filter (fun a => j < a)).length

/-- The occupied positions λᵢ + ℓ − i of the abacus, encoded as bits. -/
def beads : List ℕ → ℕ
  | [] => 0
  | a :: as => 2 ^ (a + as.length) + beads as

/-- A set bit at i is a gap with a bead at i + r, hence a removable r-hook. -/
def gaps (b r : ℕ) : ℕ :=
  (b >>> r) ^^^ ((b >>> r) &&& b)

/-- Sum over the possible moves. The height is the number of beads crossed.
Each step deletes the largest target from the mask of remaining targets. -/
def hookSum (b r : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel + 1, mask =>
    if mask = 0 then 0 else
      let i := mask.log2
      let height := ((List.range (r - 1)).filter fun j => b.testBit (i + 1 + j)).length
      let next := b - 2 ^ (i + r) + 2 ^ i
      (-1 : ℤ) ^ height * f next + hookSum b r f fuel (mask - 2 ^ i)

/-- Murnaghan–Nakayama on the full cycle list, including fixed points.
The bit length bounds the number of possible targets. -/
def mn : List ℕ → ℕ → ℤ
  | [], _ => 1
  | r :: rs, b => hookSum b r (mn rs) (b.log2 + 1) (gaps b r)

/-- Process cycles of length divisible by four first. -/
def cycles (n : ℕ) (c : List ℕ) : List ℕ :=
  c.filter (fun r => r % 4 == 0) ++ c.filter (fun r => r % 4 != 0) ++
    List.replicate (n - c.sum) 1

/-- Hook-length formula at the identity, using zero-based row and column indices. -/
def degree (p : List ℕ) : ℕ :=
  p.sum.factorial / ((List.range p.length).map fun i =>
    ((List.range (p.getD i 0)).map fun j =>
      p.getD i 0 - j + ((p.filter fun a => j < a).length - (i + 1))).prod).prod

/-- Irreducible Aₙ character value on a nonsplit class, given the nontrivial cycles. -/
def row (n : ℕ) (p c : List ℕ) : ℤ :=
  let z : ℤ := if c.isEmpty then ↑(degree p) else mn (cycles n c) (beads p)
  if p = transpose p then z / 2 else z

noncomputable def value {n : ℕ} (p : List ℕ) (g : alternatingGroup (Fin n)) : ℤ :=
  row n p (g.val.cycleType.sort (· ≥ ·))

def Six {n : ℕ} (t : alternatingGroup (Fin n)) : Prop :=
  t.val.cycleType = ↑([2, 2, 2, 2, 2, 2] : List ℕ)

def Special (n : ℕ) (p : List ℕ) : Prop :=
  (∀ g : alternatingGroup (Fin n), 4 ∣ orderOf g.val → value p g = 0) ∧
  ∃ t : alternatingGroup (Fin n), Six t ∧ ∃ k : ℕ, (value p t).natAbs = 2 ^ k

/-- Rank, covering partition, degree and value on six disjoint transpositions. -/
def examples : List (ℕ × List ℕ × ℤ × ℤ) :=
  [(12, [6,3,1,1,1], 3696, 16), (13, [7,4,1,1], 6864, -16),
   (15, [8,5,2], 32032, 32)]

theorem main :
    (∀ n : ℕ, 3 ≤ n → n ≤ 15 → ∀ p, IsPartition n p →
      (Special n p ↔ ∃ q d v, (n, q, d, v) ∈ examples ∧ (p = q ∨ p = transpose q))) ∧
    (∀ n q d v, (n, q, d, v) ∈ examples →
      q ≠ transpose q ∧ ∀ p, p = q ∨ p = transpose q →
        IsPartition n p ∧ Special n p ∧ value p (1 : alternatingGroup (Fin n)) = d ∧
        ∀ t : alternatingGroup (Fin n), Six t → value p t = v) := by sorry

end OMA.S_mo_438478_c2
