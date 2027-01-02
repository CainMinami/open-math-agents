-- corrects: mse-3268475
import Mathlib

/-!
https://math.stackexchange.com/questions/3268475
Each entry counts halvings after one odd step. The proposed modular test
uses candidate counts. Assuming they already describe a path to one
would assume the very equality the test is meant to establish.
-/
namespace OMA.S_mse_3268475_c2

def tcr : List ℕ → ℕ
  | [] => 0
  | e :: es => 3 ^ es.length + 2 ^ e * tcr es

def path : List ℕ → ℕ → ℕ → Prop
  | [], n, m => n = m
  | e :: es, n, m => Odd n ∧ ∃ q, 2 ^ e * q = 3 * n + 1 ∧ path es q m

def test (n : ℕ) (es : List ℕ) (χ : ℕ) : Prop :=
  2 ≤ es.length ∧ (∀ e ∈ es, 0 < e) ∧ n * 3 ^ es.length < 2 ^ es.sum ∧
  2 ^ es.sum ≡ tcr es [MOD n] ∧ χ < n ∧
  2 ^ es.sum * χ ≡ tcr es [MOD n] ∧ 3 ^ (es.length - 1) ≡ χ [MOD n]

/-- Solve the congruence, identify its meaning on genuine trajectories,
and show that even both proposed congruences allow arbitrarily large
spurious halving counts for a fixed odd input. -/
theorem main :
    (∀ n : ℕ, Odd n → ∀ (es : List ℕ) (χ : ℕ),
      (2 ^ es.sum * χ ≡ tcr es [MOD n] ↔
       χ ≡ ((n + 1) / 2) ^ es.sum * tcr es [MOD n])) ∧
    (∀ (es : List ℕ) (n m : ℕ), path es n m →
      2 ^ es.sum * m = n * 3 ^ es.length + tcr es ∧
      (Odd n → ∀ χ : ℕ, 2 ^ es.sum * χ ≡ tcr es [MOD n] ↔ χ ≡ m [MOD n])) ∧
    (∃ n : ℕ, 1 < n ∧ Odd n ∧ ∀ B : ℕ, ∃ (es : List ℕ) (χ : ℕ),
      B < es.sum ∧ test n es χ ∧
      2 ^ es.sum ≠ n * 3 ^ es.length + tcr es ∧ ¬ path es n 1) := by sorry

end OMA.S_mse_3268475_c2
