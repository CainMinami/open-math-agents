-- corrects: mo-424394
import Mathlib

/-!
# A marked-block proof of the cumulant identity
MathOverflow 424394, Tom Copeland.

Use the labelled ordered-partition expansion of the exponential generating
functions. With g = f - 1, the coefficient of x^n/n! in g^r enumerates r
nonempty blocks in order. Choosing the first block gives exactly the recursion
below. Summing with signs gives 1/f, the signed permutohedron face enumerator.
For log f the weight of r+1 ordered blocks is (-1)^r/(r+1), since each
cyclic order has r+1 linear representatives.

The certificate refines differentiation by the position of the marked block.
The marked block contributes no variable. Each position separately counts
a k-subset of the labels and an ordered partition of its complement.
-/

namespace OMA.S_mo_424394_c2
open Finset
noncomputable section

abbrev R := MvPolynomial ℕ ℚ

def block (j : ℕ) : R := if j = 0 then 0 else MvPolynomial.X j

def prepend (a : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n+1), (n.choose j : R) * block j * a (n-j)

def ordered : ℕ → ℕ → R
  | 0 => fun n => if n = 0 then 1 else 0
  | r+1 => prepend (ordered r)

/-- Mark position i (zero based) in r+1 ordered blocks, requiring size k. -/
def marked (k : ℕ) : ℕ → ℕ → ℕ → R
  | 0, r => fun n => (n.choose k : R) * ordered r (n-k)
  | _i+1, 0 => fun _ => 0
  | i+1, r+1 => prepend (marked k i r)

def cum (n : ℕ) : R :=
  ∑ r ∈ range n, MvPolynomial.C ((-1 : ℚ)^r / (r+1 : ℚ)) * ordered (r+1) n

def p (n : ℕ) : R :=
  ∑ r ∈ range (n+1), (-1 : R)^r * ordered r n

theorem main : ∀ n k : ℕ, 1 ≤ k →
    (∀ r : ℕ, MvPolynomial.pderiv k (ordered (r+1) n) =
      ∑ i ∈ range (r+1), marked k i r n) ∧
    (∀ r i : ℕ, i ≤ r → marked k i r n =
      ∑ S ∈ powersetCard k (range n), ordered r ((range n \ S).card)) ∧
    MvPolynomial.pderiv k (cum n) = (n.choose k : R) * p (n-k) := by
  sorry

end
end OMA.S_mo_424394_c2
