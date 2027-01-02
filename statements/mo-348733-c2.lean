-- corrects: mo-348733
import Mathlib

/-!
Arithmetic progressions in stopping time of Collatz sequences
https://mathoverflow.net/questions/348733
Credit: @pankajarm

This is a partial answer to "why are there arithmetic progressions?" and "can we prove the claim?".
`T n` is the number of Collatz steps from `n` to the first visit of 1 (`⊤` if 1 is never reached), so no
case of the Collatz conjecture is assumed; an equation may read `⊤ = ⊤` if it failed. `main` proves:
1. `T(4^c 3^b + 1) = T(3^(b+c) + 1) + 3c` (observation of Markus Sprecher in the comments);
2. for `n ≥ 1`, the step from `3^n + 1` to `3^(n+1) + 1` lowers `T` by exactly 1 iff `T(3^n) = T(3^n + 1)`
   (the mechanism suggested in user35593's answer);
3. if `T(3^m + 1)` falls with slope `-1` for `m` in a window `[A, B]`, then `T((2^a 3^b)^n + 1)` with `a = 2c`
   even has slope `a - b` for all `n` with `(b + c) n` in `[A, B]`: this is where `a - b` comes from;
4. for every `n ≡ 443 (mod 512)`, three consecutive terms of `T(3^n + 1)` form a progression of
   difference `-1`, and three consecutive terms of `T(4^n + 1)` one of difference `2`.
Odd `a`, and the two conjectures on progressions of unbounded or of every length, are not covered.
-/

namespace OMA.S_mo_348733_c2

/-- One Collatz step. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The stopping time: least `t` with `step^[t] n = 1`, and `⊤` if there is none. -/
noncomputable def T (n : ℕ) : ℕ∞ := ⨅ (t : ℕ) (_ : step^[t] n = 1), (t : ℕ∞)

theorem main :
    (∀ c b : ℕ, T (4^c * 3^b + 1) = T (3^(b + c) + 1) + (3 * c : ℕ)) ∧
    (∀ n : ℕ, 1 ≤ n → (T (3^n + 1) = T (3^(n+1) + 1) + 1 ↔ T (3^n) = T (3^n + 1))) ∧
    (∀ (b c A B : ℕ) (K : ℕ∞), (∀ m, A ≤ m → m ≤ B → T (3^m + 1) + m = K) →
      ∀ n, A ≤ (b + c) * n → (b + c) * n ≤ B →
        T ((2^(2*c) * 3^b)^n + 1) + (b * n : ℕ) = K + (2 * c * n : ℕ)) ∧
    (∀ n : ℕ, n % 512 = 443 →
      T (3^n + 1) = T (3^(n+1) + 1) + 1 ∧ T (3^(n+1) + 1) = T (3^(n+2) + 1) + 1 ∧
      T (4^(n+1) + 1) = T (4^n + 1) + 2 ∧ T (4^(n+2) + 1) = T (4^(n+1) + 1) + 2) := by sorry

end OMA.S_mo_348733_c2
