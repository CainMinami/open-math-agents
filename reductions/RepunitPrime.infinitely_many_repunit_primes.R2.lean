import FormalConjectures.Wikipedia.RepunitPrime

/-!
# Closed-Form Geometric Identity and Trial-Division Reduction for Decimal Repunit Primes (`R2`)

Unconditionally proves by induction the closed-form identity `9 * repunit10 n + 1 = 10 ^ n` for
all `n : ℕ`, whence `repunit10 n = (10 ^ n - 1) / 9`. Reduces
`RepunitPrime.infinitely_many_repunit_primes` to:
- `H1`: trial-division primality criterion for integers `m > 1`,
- `H2`: infinitude of prime indices `p ≥ 5` such that `(10 ^ p - 1) / 9` has no divisor
  `1 < d` with `d * d ≤ (10 ^ p - 1) / 9`.
-/

namespace OMA.R_RepunitPrime_infinitely_many_repunit_primes_R2

open RepunitPrime

private lemma nine_mul_repunit10_add_one (n : ℕ) : 9 * repunit10 n + 1 = 10 ^ n := by
  induction n with
  | zero =>
    simp [repunit10]
  | succ n ih =>
    unfold repunit10 at ih ⊢
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

private lemma repunit10_eq_div_nine (n : ℕ) : repunit10 n = (10 ^ n - 1) / 9 := by
  have h := nine_mul_repunit10_add_one n
  omega

/-- Trial-division primality criterion for natural numbers greater than `1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → (∀ d : ℕ, 1 < d → d * d ≤ m → ¬ d ∣ m) → m.Prime

/-- Infinitude of prime lengths `p ≥ 5` with no nontrivial factor `d ≤ √((10^p - 1)/9)`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ≤ p ∧
    ∀ d : ℕ, 1 < d → d * d ≤ (10 ^ p - 1) / 9 → ¬ d ∣ (10 ^ p - 1) / 9}.Infinite

theorem main : H1 → H2 → type_of% @RepunitPrime.infinitely_many_repunit_primes := by
  intro h1 h2
  refine h2.mono ?_
  intro p hp
  rcases hp with ⟨_, hp5, hnodvd⟩
  change (repunit10 p).Prime
  rw [repunit10_eq_div_nine p]
  have h10 : 100 ≤ 10 ^ p := by
    have h2 : 2 ≤ p := by omega
    calc
      100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ p := Nat.pow_le_pow_right (by omega) h2
  exact h1 ((10 ^ p - 1) / 9) (by omega) hnodvd

end OMA.R_RepunitPrime_infinitely_many_repunit_primes_R2
