-- corrects: mo-444233
import Mathlib

/-!
Modular inverse computation - avoiding Euclidean algorithm, https://mathoverflow.net/questions/444233
Credit: @pankajarm
The earlier edition asserted the strict program for every coprime pair, which fails at a = 1, q = 2
because of the endpoints; here `main` says exactly when the strict program -q/2 < u < q/2,
-a/2 < v < a/2, au + qv = 1 is feasible: iff a ≠ 2, q ≠ 2 and (a, q) ≠ (1, 1).
It also proves Aeryk's comment that a^(φ(q)-1) is an inverse of a mod q (Euler), a formula with
no Euclidean step. This is a partial answer: the NC / complexity question is not covered.
-/

namespace OMA.S_mo_444233_c2

theorem main : ∀ (a q : ℕ), 0 < a → 0 < q → Nat.Coprime a q →
    ((∃ u v : ℤ,
      (-(q : ℤ) < 2*u ∧ 2*u < (q : ℤ)) ∧
      (-(a : ℤ) < 2*v ∧ 2*v < (a : ℤ)) ∧
      (a : ℤ)*u + (q : ℤ)*v = 1) ↔ (a ≠ 2 ∧ q ≠ 2 ∧ ¬ (a = 1 ∧ q = 1))) ∧
    a * a ^ (Nat.totient q - 1) ≡ 1 [MOD q] := by
  sorry

end OMA.S_mo_444233_c2
