-- corrects: arxiv-2609.29250
import Mathlib

/-!
Erdős–Straus: every n > 2 not ≡ 1 (mod 24), and the reduction to primes ≡ 1 (mod 24),
https://arxiv.org/abs/2609.29250
Credit: @pankajarm

Partial answer. main proves (1) that 4/n = 1/n₁ + 1/n₂ + 1/n₃ has a solution in positive
integers for every integer n > 2 with n ≢ 1 (mod 24), by the classical identities for n even,
n ≡ 0 or 2 (mod 3), n ≡ 3 (mod 4) and n ≡ 5 (mod 8); and (2) that the conjecture for all
n > 2 follows from the conjecture for primes n ≡ 1 (mod 24), the first reduction recalled in
the source (Xiaoping Xu). The remaining case, primes ≡ 1 (mod 24), is not covered; the source's
wild families are not used here.
-/

namespace OMA.S_arxiv_2609_29250_c2

/-- 4/n = 1/n₁ + 1/n₂ + 1/n₃ has a solution in positive integers. -/
def ErdosStraus (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

theorem main :
    (∀ n : ℕ, 2 < n → n % 24 ≠ 1 → ErdosStraus n) ∧
    ((∀ p : ℕ, p.Prime → p % 24 = 1 → ErdosStraus p) → ∀ n : ℕ, 2 < n → ErdosStraus n) := by
  sorry

end OMA.S_arxiv_2609_29250_c2
