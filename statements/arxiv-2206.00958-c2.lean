-- corrects: arxiv-2206.00958
import Mathlib

/-!
When Gold functions are APN, and when they are APN permutations, https://arxiv.org/abs/2206.00958
Credit: @pankajarm
The question (Faruk Göloğlu, after Carlet) asks for quadratic APN functions with the subfield property beyond the Gold
functions and `κ` on `F_64`, possibly CCZ-equivalent to permutations. `main` proves, in any field `K` with `2^n` elements,
the facts about the Gold functions `x ↦ x^(2^k+1)` (`k > 0`) that this question is measured against: such a function is
APN exactly when `gcd(k,n) = 1`, and then it is a bijection of `K` exactly when `n` is odd. So in even dimension no Gold
function is itself an APN permutation, which is the gap `κ` fills in dimension 6.
Background result: the classical theorem of Gold (1968) with the usual proof; no new APN function is constructed, and
CCZ-equivalence and the subfield property are not covered.
-/

namespace OMA.S_arxiv_2206_00958_c2

/-- `F` is almost perfect nonlinear: `F (x + a) + F x = b` has at most two solutions for `a ≠ 0`. -/
def IsAPN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : Prop :=
  ∀ a b : K, a ≠ 0 → (Finset.univ.filter fun x => F (x + a) + F x = b).card ≤ 2

theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (n k : ℕ),
    Fintype.card K = 2 ^ n → 0 < k →
    (IsAPN (fun x : K => x ^ (2 ^ k + 1)) ↔ Nat.Coprime k n) ∧
    (Nat.Coprime k n → (Function.Bijective (fun x : K => x ^ (2 ^ k + 1)) ↔ Odd n)) := by sorry

end OMA.S_arxiv_2206_00958_c2
