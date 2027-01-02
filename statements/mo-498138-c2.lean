-- corrects: mo-498138
import Mathlib

/-!
Is Landau's 4th problem the smallest unsolved problem in number theory?, https://mathoverflow.net/questions/498138
Credit: @pankajarm

Background result on the two short statements in Thomas Bloom's comments, read over the positive integers. `main` proves:
(1) ∀x ∃y ∀u ∀v, (x+y)(x+y)+1 ≠ (u+1)(v+1), with all variables ≥ 1 (the size 22 form), holds iff n² + 1 is prime for
infinitely many n; (2) a positive n is powerful (p ∣ n implies p² ∣ n for primes p) iff n = b²c³ for some b, c; hence
(3) ∀a ∀b ∀c, a(a+1)(a+2) ≠ b²c³ over positive integers says exactly that no product of three consecutive positive integers
is powerful (the Erdős–Selfridge conjecture); (4) n² + 1 prime forces n = 1 or n even. Both conjectures stay open, and the
minimality of size 24 or 22 is not addressed.
-/

namespace OMA.S_mo_498138_c2

/-- `n` is powerful: every prime factor of `n` divides it at least twice. -/
def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem main :
    ((∀ x : ℕ, 1 ≤ x → ∃ y : ℕ, 1 ≤ y ∧ ∀ u v : ℕ, 1 ≤ u → 1 ≤ v → (x + y) * (x + y) + 1 ≠ (u + 1) * (v + 1)) ↔
      ∀ x : ℕ, ∃ n : ℕ, x ≤ n ∧ (n * n + 1).Prime) ∧
    (∀ n : ℕ, 0 < n → (Powerful n ↔ ∃ b c : ℕ, n = b * b * c * c * c)) ∧
    ((∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * (a + 1) * (a + 2) ≠ b * b * c * c * c) ↔
      ∀ a : ℕ, 0 < a → ¬ Powerful (a * (a + 1) * (a + 2))) ∧
    (∀ n : ℕ, (n * n + 1).Prime → n = 1 ∨ Even n) := by sorry

end OMA.S_mo_498138_c2
