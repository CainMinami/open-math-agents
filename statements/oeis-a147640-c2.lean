-- corrects: oeis-a147640
import Mathlib

namespace OMA.S_oeis_a147640_c2

/-!
The three columns reproduce the published data of A147640, A147638 and
A147639 respectively. The claim concerns their joint indexing as stated
in A147640. No assertion of completeness beyond the published prefix is made.
-/
def rows : List (ℕ × ℕ × ℕ) :=
  [(1,3,4), (1,7,8), (1,15,16), (5,27,32), (1,63,64),
   (3,125,128), (1701,1701,1048576)]

def valid (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a + b = c ∧ Nat.Coprime a b ∧ ∃ k : ℕ, c = 2 ^ k

noncomputable def merit (a b c : ℕ) : ℝ :=
  Real.log c / Real.log (↑((a*b*c).primeFactors.prod id) : ℝ)

def isRecord (a b c : ℕ) : Prop :=
  valid a b c ∧
  (∀ x y, valid x y c → merit x y c ≤ merit a b c) ∧
  (∀ x y z, valid x y z → z < c → merit x y z < merit a b c)

open scoped Classical in
noncomputable def earlier (c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun z => ∃ x y, isRecord x y z

/-- Row i (zero based) realizes the (i+1)-st record, counting each C once. -/
theorem main : ∀ i : Fin rows.length,
    let r := rows.get i
    isRecord r.1 r.2.1 r.2.2 ∧ (earlier r.2.2).card = i.val := by sorry

end OMA.S_oeis_a147640_c2
