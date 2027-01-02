-- corrects: mse-4238053
import Mathlib

/-!
https://math.stackexchange.com/questions/4238053

For n = m*t, the denominators are d*t, b*n and c*n.
The first clause generates identities by solving for m. The next clauses
check the posted table and all four progressions (without needing primality).
The last progression includes 73 and misses every posted congruence class.
-/
namespace OMA.S_mse_4238053_c2

def Family (m d b c : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t →
    0 < d*t ∧ 0 < b*(m*t) ∧ 0 < c*(m*t) ∧
    (4 : ℚ) / (m*t) = 1 / (d*t) + 1 / (b*(m*t)) + 1 / (c*(m*t))

theorem main :
    (∀ m d b c : ℕ, 0 < m → 0 < d → 0 < b → 0 < c →
      (Family m d b c ↔ m*b*c + d*c + d*b = 4*d*b*c)) ∧
    Family 2 1 1 1 ∧
    Family 3 1 2 2 ∧
    Family 5 2 1 2 ∧
    Family 7 2 4 4 ∧
    Family 11 4 1 4 ∧
    Family 13 4 2 4 ∧
    Family 17 6 1 6 ∧
    Family 19 6 2 3 ∧
    Family 23 8 1 8 ∧
    Family 29 10 1 10 ∧
    (∀ k : ℕ, Family (3*k+2) (k+1) 1 (k+1)) ∧
    (∀ k : ℕ, Family (4*k+3) (k+1) (2*k+2) (2*k+2)) ∧
    (∀ k : ℕ, Family (8*k+5) (2*k+2) (2*k+2) (k+1)) ∧
    (∀ k : ℕ, Family (12*k+9) (3*k+3) (2*k+2) (2*k+2)) ∧
    (∀ k : ℕ, let m := 240*k+73
      m % 3 ≠ 2 ∧ m % 4 ≠ 3 ∧ m % 8 ≠ 5 ∧ m % 12 ≠ 9 ∧
      Family m (60*k+20) (12*k+4) (30*k+10)) := by sorry

end OMA.S_mse_4238053_c2
