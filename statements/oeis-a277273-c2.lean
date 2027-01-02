-- corrects: oeis-a277273
import Mathlib

/-!
OEIS A277273, R. Israel's remark. https://oeis.org/A277273
Dickson's conjecture is used only as a hypothesis for the infinitude claims.
-/

namespace OMA.S_oeis_a277273_c2

def InSeq (k : ℕ) : Prop :=
  0 < k ∧ ArithmeticFunction.sigma 1 k = ArithmeticFunction.sigma 1 (k - k.divisors.card)

def Good (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (3 * p + 2).Prime ∧ (3 * p + 8).Prime

/-- Dickson's conjecture for finite lists of linear forms with positive slopes
and nonnegative intercepts, assuming no prime always divides their product.
Arbitrary integer intercepts can be made nonnegative by translating the input. -/
def Dickson : Prop :=
  ∀ L : List (ℕ × ℕ), (∀ f ∈ L, 0 < f.1) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ L, ¬ q ∣ f.1 * n + f.2) →
    {n : ℕ | ∀ f ∈ L, Nat.Prime (f.1 * n + f.2)}.Infinite

theorem main :
    (∀ p : ℕ, Good p → InSeq ((p + 2) * (3 * p + 2))) ∧
    (∀ k ∈ [55, 119, 1007, 118007, 6120407, 8350007, 13083407, 51875207],
      InSeq k ∧ ∃ p : ℕ, Good p ∧ k = (p + 2) * (3 * p + 2)) ∧
    (Dickson → {p : ℕ | Good p}.Infinite ∧
      {k : ℕ | InSeq k ∧ ∃ p : ℕ, Good p ∧ k = (p + 2) * (3 * p + 2)}.Infinite) := by
  sorry

end OMA.S_oeis_a277273_c2
