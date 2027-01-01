-- corrects: mo-230335
import Mathlib

/-!
Bit complexity versus arithmetic complexity of polynomial multiplication, https://mathoverflow.net/questions/230335
Credit: @pankajarm
The parent bounds the `m`-th product coefficient by `(m+1) A B`. `main` adds the sharp degree form and the word size:
(1) if `deg P ≤ d₁`, `deg Q ≤ d₂` and the coefficients are bounded by `A`, `B`, every coefficient of `P * Q` has
absolute value at most `(min d₁ d₂ + 1) A B`; (2) this is attained by `P = 1 + X + ... + X^d₁`,
`Q = 1 + ... + X^d₂` (`A = B = 1`) at index `min d₁ d₂`; (3) hence coefficients of `b₁`- and `b₂`-bit inputs
(`|c| < 2^b`) have `|c| < 2^(b₁ + b₂ + ⌈log₂(min d₁ d₂ + 1)⌉)`, the `O(b₁ + b₂ + log(d₁ + d₂))` word size in the
question. This is a partial answer: the operation counts for FFT or Fürer multiplication are not covered.
-/

namespace OMA.S_mo_230335_c2

open Polynomial

/-- `1 + X + ... + X^d`. -/
noncomputable def ones (d : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (d + 1), X ^ i

theorem main :
    (∀ (P Q : ℤ[X]) (d₁ d₂ : ℕ) (A B : ℤ), P.natDegree ≤ d₁ → Q.natDegree ≤ d₂ →
      (∀ k, |P.coeff k| ≤ A) → (∀ k, |Q.coeff k| ≤ B) →
      ∀ m, |(P * Q).coeff m| ≤ ((min d₁ d₂ + 1 : ℕ) : ℤ) * A * B) ∧
    (∀ d₁ d₂ : ℕ, (ones d₁).natDegree ≤ d₁ ∧ (ones d₂).natDegree ≤ d₂ ∧
      (∀ k, |(ones d₁).coeff k| ≤ 1) ∧ (∀ k, |(ones d₂).coeff k| ≤ 1) ∧
      (ones d₁ * ones d₂).coeff (min d₁ d₂) = ((min d₁ d₂ + 1 : ℕ) : ℤ)) ∧
    (∀ (P Q : ℤ[X]) (d₁ d₂ b₁ b₂ : ℕ), P.natDegree ≤ d₁ → Q.natDegree ≤ d₂ →
      (∀ k, |P.coeff k| < 2 ^ b₁) → (∀ k, |Q.coeff k| < 2 ^ b₂) →
      ∀ m, |(P * Q).coeff m| < 2 ^ (b₁ + b₂ + Nat.clog 2 (min d₁ d₂ + 1))) := by sorry

end OMA.S_mo_230335_c2
