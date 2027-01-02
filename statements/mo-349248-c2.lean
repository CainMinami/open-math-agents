-- corrects: mo-349248
import Mathlib

/-!
Extending fermat's last theorem, https://mathoverflow.net/questions/349248
Credit: @pankajarm
Partial answer: the claim is proved for infinitely many lengths and exponents, for all n, d, a. Let p be an odd prime,
m a positive multiple of p - 1, and let the number of terms be u + 1 = p t, where p divides neither t nor t + 1. Then
n^m + (n+d)^m + ... + (n+ud)^m is never an m-th power of a natural number, for any n ≥ 1, d ≥ 1. The case p = 3
says: for every even exponent m ≥ 4 the claim holds for every length u + 1 congruent to 3 mod 9, in particular for
three terms in arithmetic progression. The proof is a congruence mod p and p^2 followed by a descent. Odd exponents
with three or more terms, and the remaining lengths, are not covered and stay open here.
-/

namespace OMA.S_mo_349248_c2

/-- the claim of the question for the exponent `m` and the number `u + 1` of terms -/
def Claim (m u : ℕ) : Prop :=
  ∀ n d a : ℕ, 1 ≤ n → 1 ≤ d → 1 ≤ a → ∑ q ∈ Finset.range (u + 1), (n + q * d) ^ m ≠ a ^ m

theorem main :
    (∀ p m t u : ℕ, p.Prime → p ≠ 2 → 1 ≤ m → (p - 1) ∣ m → ¬ p ∣ t → ¬ p ∣ t + 1 → u + 1 = p * t →
      Claim m u) ∧
    (∀ m u : ℕ, 4 ≤ m → Even m → (u + 1) % 9 = 3 → Claim m u) := by sorry

end OMA.S_mo_349248_c2
