-- corrects: mo-262500
import Mathlib

/-!
# Integer compositions with quadratic sum constraint
Source https://mathoverflow.net/questions/262500

Kronecker substitution gives an exact alternative to the table recursion.
For fixed n and q a single power supplies the entire histogram. Form the sparse
integer by setting n blocks (round the radix up to a power of two if desired).
Binary powering takes O(log q) large integer multiplications, followed by
digit extraction. This saves arithmetic operations, with a tradeoff in operand
size. No unit cost for large integers in the bit model is implied.
-/

namespace OMA.S_mo_262500_c2

/-- Index k represents the positive part k+1. Every part is at most n. -/
def X (n q b : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin q → Fin n =>
    (∑ j, ((f j).val + 1)) = n ∧
    (∑ j, ((f j).val + 1).choose 2) = b).card

def packed (n q B : ℕ) : ℕ :=
  (∑ i : Fin n, B ^ ((i.val + 1) * (n^2 + 1) + (i.val + 1).choose 2)) ^ q

theorem main : ∀ n q b B : ℕ, 1 ≤ q → q ≤ n → 1 ≤ b → b ≤ n.choose 2 →
    n ^ q < B →
    X n q b = packed n q B / B ^ (n * (n^2 + 1) + b) % B := by sorry

end OMA.S_mo_262500_c2
