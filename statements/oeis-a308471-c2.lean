-- corrects: oeis-a308471
import Mathlib

/-!
Daniel Forgues's conjecture as reported at https://oeis.org/A308471.
A051451 has offset 1. Its endpoints (A000961) start with 1, followed
by the prime powers in increasing order. Nat.nth counts from zero.
-/
namespace OMA.S_oeis_a308471_c2

def A057660 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, n / Nat.gcd n k

def ratio (n : ℕ) : ℚ := (A057660 n : ℚ) / ((n : ℚ) * (n - 1 : ℚ) + 1)

def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ∈ Finset.Ico 1 n, ratio n < ratio m

noncomputable def A051451 (k : ℕ) : ℕ :=
  let x := Nat.nth (fun j : ℕ => j = 1 ∨ IsPrimePow j) (k - 1)
  (Finset.Icc 1 x).lcm id

theorem main : ∀ n : ℕ, IsTerm n ↔ (n = 4 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = A051451 k) := by
  sorry

end OMA.S_oeis_a308471_c2
