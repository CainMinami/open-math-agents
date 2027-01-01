-- corrects: oeis-a366133
import Mathlib

namespace OMA.S_oeis_a366133_c2

/-!
Asveld (1989), §3, Lemma 3.1 and Table 2. Coordinates are in the
falling factorial basis e_j = x(x-1)⋯(x-j+1), with degree bound n.
The coefficient of e_k in D e_j for k < j is
choose(j,k) (-1)^(j-k-1) (j-k-1)!.
-/
def derivRow (n : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Ioc k n, a j * (j.choose k : ℤ) *
    ((-1 : ℤ) ^ (j - k - 1) * ((j - k - 1).factorial : ℤ))

/-- Iterate P ↦ e_n + D P + D² P starting at e_n. -/
def iterateRow (n : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun k => if k = n then 1 else 0
  | r + 1 => fun k =>
    let a := iterateRow n r
    (if k = n then 1 else 0) + derivRow n a k + derivRow n (derivRow n a) k

/-- A366133. Since D + D² lowers degree, n steps give the coefficients
of Asveld's Π_n satisfying Π_n - D Π_n - D² Π_n = e_n. -/
def triangle (n k : ℕ) : ℤ := iterateRow n n k

theorem main :
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → (p : ℤ) ∣ triangle p k) ∧
    (∀ m k : ℕ, 0 < k → k < 2 ^ m → Odd k →
      ((2 ^ m : ℕ) : ℤ) ∣ triangle (2 ^ m) k) := by sorry

end OMA.S_oeis_a366133_c2
