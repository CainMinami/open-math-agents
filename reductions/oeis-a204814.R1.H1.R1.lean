import OMAReductions.R_oeis_a204814_R1

namespace OMA.R_oeis_a204814_R1_H1_R1

/-- Bertrand's postulate proves `2` is a Ramanujan prime, resolving every `n > 10000`
whose partner `2 * n - 2` passes the finite Ramanujan window check up to `n^2`. -/
def H1 : Prop :=
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  ∀ n : ℕ, 10000 < n →
    (∀ x : ℕ, 2 * n - 2 ≤ x → x ≤ n ^ 2 → D (2 * n - 3) < D x) →
    ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ p + q = 2 * n ∧
      (∀ x : ℕ, p ≤ x → x ≤ n ^ 2 → D (p - 1) < D x) ∧
      (∀ x : ℕ, q ≤ x → x ≤ n ^ 2 → D (q - 1) < D x)

/-- Remaining cases of `n > 10000` where `2 * n - 2` fails the Ramanujan window test. -/
def H2 : Prop :=
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  ∀ n : ℕ, 10000 < n →
    (∃ x : ℕ, 2 * n - 2 ≤ x ∧ x ≤ n ^ 2 ∧ D x ≤ D (2 * n - 3)) →
    ∃ p q : ℕ, 0 < p ∧ p ≤ q ∧ p + q = 2 * n ∧
      (∀ x : ℕ, p ≤ x → x ≤ n ^ 2 → D (p - 1) < D x) ∧
      (∀ x : ℕ, q ≤ x → x ≤ n ^ 2 → D (q - 1) < D x)

theorem main : H1 → H2 → OMA.R_oeis_a204814_R1.H1 := by
  intro h1 h2 n hn
  let D := fun x : ℕ => Nat.primeCounting x - Nat.primeCounting (x / 2)
  by_cases hq : ∀ x : ℕ, 2 * n - 2 ≤ x → x ≤ n ^ 2 → D (2 * n - 3) < D x
  · exact h1 n hn hq
  · push Not at hq
    exact h2 n hn hq

end OMA.R_oeis_a204814_R1_H1_R1
