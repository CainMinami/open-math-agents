-- corrects: mo-119611
import Mathlib

/-!
A072868, https://mathoverflow.net/questions/119611

Generate candidates from the smaller partner m. The gap from m to the
output is the aliquot sum of m. For each output bound B, only arguments
below B are needed for the partner search. The second assertion gives a
direct construction and converse on powers of two. Exhaustiveness of
this particular family is conjectural and is not assumed.
-/
namespace OMA.S_mo_119611_c2

open scoped ArithmeticFunction.sigma

def aliquot (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

def generate (B : ℕ) : Finset ℕ :=
  ((Finset.range B).filter fun m =>
    1 < m ∧ m + aliquot m ≤ B ∧ aliquot (m + aliquot m) = m).image
      (fun m => m + aliquot m)

theorem main :
    (∀ B n : ℕ, n ∈ generate B ↔
      0 < n ∧ n ≤ B ∧ σ 1 (σ 1 n - n) = n) ∧
    (∀ k : ℕ, σ 1 (σ 1 (2 ^ k) - 2 ^ k) = 2 ^ k ↔
      Nat.Prime (2 ^ k - 1)) := by sorry

end OMA.S_mo_119611_c2
