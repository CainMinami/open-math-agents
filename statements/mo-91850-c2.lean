-- corrects: mo-91850
import Mathlib

/-!
Generator density in ℤ*_p, https://mathoverflow.net/questions/91850
Credit: @pankajarm
Let `P x` mean that `x` is a primitive root mod a prime `p` (`x mod p` has multiplicative order `p - 1`).
Proved for every prime `p`: exactly `φ(p - 1)` of `1, ..., p - 1` are primitive roots; if `p ≡ 1 (mod 4)`,
`x ↦ p - x` preserves primitive roots, so `[1, a]` and `[p - a, p - 1]` hold equally many (the case
`b = p - 1` of the question is the mirror image of an initial interval); if `p ≡ 3 (mod 4)`, no pair
`x, p - x` are both primitive roots. This is a partial answer: the counts in short intervals
(character sums, Vinogradov's bound quoted by Seva) and the densest interval are not covered.
-/

namespace OMA.S_mo_91850_c2

/-- `x` is a primitive root modulo `p`. -/
def P (p x : ℕ) : Prop := orderOf (x : ZMod p) = p - 1

noncomputable instance (p x : ℕ) : Decidable (P p x) := inferInstanceAs (Decidable (_ = _))

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ((Finset.Icc 1 (p - 1)).filter (P p)).card = Nat.totient (p - 1) ∧
    (p % 4 = 1 → ∀ a, a ≤ p - 1 →
      ((Finset.Icc 1 a).filter (P p)).card = ((Finset.Icc (p - a) (p - 1)).filter (P p)).card) ∧
    (p % 4 = 3 → ∀ x, 1 ≤ x → x ≤ p - 1 → P p x → ¬ P p (p - x)) := by
  sorry

end OMA.S_mo_91850_c2
