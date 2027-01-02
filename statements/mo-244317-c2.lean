-- corrects: mo-244317
import Mathlib

/-!
Chowla's construction of primes with least quadratic non-residue ≫ log p, https://mathoverflow.net/questions/244317
Credit: @pankajarm
Qualitative form of the construction in the question: for every bound y there are infinitely many primes p
for which every natural a < y is a square mod p (so the least non-residue of p is at least y). Proof follows the
question's idea: p ≡ 1 (mod 8·y!) by Dirichlet, then quadratic reciprocity. This is a partial answer: the size
y ≫ log p (which needs Linnik) and the sharper bounds of Graham–Ringrose and Montgomery are not covered.
-/

namespace OMA.S_mo_244317_c2

theorem main : ∀ y N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
    ∀ a : ℕ, a < y → IsSquare ((a : ℕ) : ZMod p) := by sorry

end OMA.S_mo_244317_c2
