-- corrects: mo-503764
import Mathlib

/-!
Is there a group-theoretical underpinning to Giuga's conjecture?, https://mathoverflow.net/questions/503764
Credit: @pankajarm
Giuga's conjecture says that an integer `n ≥ 2` with `n ∣ 1 + ∑_{k=1}^{n-1} k^(n-1)` is prime. Proved for every `n ≥ 2`:
the divisibility holds if and only if the exponent of the unit group of `ZMod n` divides `n - 1` and every prime
`p ∣ n` also divides `n / p - 1`; it also holds if and only if `p` and `p - 1` both divide `n / p - 1` for every prime
`p ∣ n` (Giuga's 1950 criterion); and such an `n` is squarefree. The last clause rewrites the conjecture itself in
terms of the exponent of the unit group.
Background result: this gives a group-theoretic form of the condition, resting on a known criterion. It neither proves
nor refutes Giuga's conjecture and does not say whether group theory makes it less believable.
-/

namespace OMA.S_mo_503764_c2

/-- The congruence `1 + ∑_{k=1}^{n-1} k^(n-1) ≡ 0 (mod n)`. -/
def GiugaSum (n : ℕ) : Prop := n ∣ 1 + ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)

/-- The exponent of the unit group of `ℤ/n` divides `n - 1`, and each prime divisor `p` of `n` divides `n / p - 1`. -/
def GroupForm (n : ℕ) : Prop :=
  Monoid.exponent (ZMod n)ˣ ∣ n - 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (GiugaSum n ↔ GroupForm n) ∧
      (GiugaSum n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 ∧ (p - 1) ∣ n / p - 1) ∧
      (GiugaSum n → Squarefree n)) ∧
    ((∀ n : ℕ, 2 ≤ n → GiugaSum n → n.Prime) ↔ ∀ n : ℕ, 2 ≤ n → GroupForm n → n.Prime) := by sorry

end OMA.S_mo_503764_c2
