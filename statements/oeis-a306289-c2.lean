-- corrects: oeis-a306289
import Mathlib

/-!
https://oeis.org/A306289 （Davis Smith，2019-02-03）。
以 n 对应 A007310(n+1)，包括辅助值 1。除原猜想的双向形式及首次出现
排除条件外，进一步确定每个素因子的前两次出现位置。
-/
namespace OMA.S_oeis_a306289_c2

def term (n : ℕ) : ℕ := 3*n + 1 + n%2

def a (n : ℕ) : ℕ := (term n).minFac

/-- A306277(m+1) -/
def other (m : ℕ) : ℕ := 5*m + 1 + 2*(m%2)

/-- A091999(m+1) = 2 * term m -/
def hit (n m : ℕ) : Prop :=
  n ≡ m [MOD 2 * term m] ∨ n ≡ other m [MOD 2 * term m]

def first (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j, 1 ≤ j → j < n → a j ≠ a n

theorem main :
    (∀ n m, 1 ≤ n → 1 ≤ m →
      (a n = term m ↔ hit n m ∧ ∀ k, 1 ≤ k → k < m → ¬ hit n k)) ∧
    (∀ n, first n ↔ 1 ≤ n ∧ (term n).Prime) ∧
    (∀ n, first n → ∀ m, 1 ≤ m → ¬ n ≡ other m [MOD 2 * term m]) ∧
    (∀ m, 1 ≤ m → (term m).Prime →
      IsLeast {n | m < n ∧ a n = term m} (term m ^ 2 / 3)) := by sorry

end OMA.S_oeis_a306289_c2
