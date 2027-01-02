-- corrects: mo-228740
import Mathlib

namespace OMA.S_mo_228740_c2

/-! https://mathoverflow.net/questions/228740
任意有限状态链的距离势形式。n 条边，首尾状态自由。
仅前 n+1 层有变量，其余坐标固定为零。解码从末层最小势出发，
逐层任选一条取等的入边。 -/

abbrev Table (m : ℕ) := ℕ → Fin m → Fin m → ℝ
abbrev Potential (m : ℕ) := ℕ → Fin m → ℝ
abbrev Path (m : ℕ) := ℕ → Fin m

variable {m : ℕ}

def feasible (n : ℕ) (T : Table m) (p : Potential m) : Prop :=
  (∀ i, p 0 i = 0) ∧ (∀ k, n < k → ∀ i, p k i = 0) ∧
  ∀ k, k < n → ∀ i j, p (k+1) j ≤ p k i + T k i j

noncomputable def objective (n : ℕ) (p : Potential m) : ℝ :=
  -(∑ k ∈ Finset.range (n+1), ∑ i, p k i)

noncomputable def cost (n : ℕ) (T : Table m) (x : Path m) : ℝ :=
  ∑ k ∈ Finset.range n, T k (x k) (x (k+1))

def tight (n : ℕ) (T : Table m) (p : Potential m) (x : Path m) : Prop :=
  ∀ k, k < n → p (k+1) (x (k+1)) = p k (x k) + T k (x k) (x (k+1))

def minimizes (n : ℕ) (T : Table m) (p : Potential m) : Prop :=
  feasible n T p ∧ ∀ q, feasible n T q → objective n p ≤ objective n q

theorem main :
    ∀ (m n : ℕ) [NeZero m] (T : Table m), (∀ k, k < n → ∀ i j, 0 ≤ T k i j) →
      (∀ p q, feasible n T p → feasible n T q →
        feasible n T (p ⊓ q) ∧ feasible n T (p ⊔ q) ∧
        objective n (p ⊓ q) + objective n (p ⊔ q) ≤ objective n p + objective n q) ∧
      (∃ p, minimizes n T p) ∧
      ∀ p, minimizes n T p →
        (∀ k, k < n → ∀ j, ∃ i, p (k+1) j = p k i + T k i j) ∧
        (∃ x, tight n T p x ∧ ∀ j, p n (x n) ≤ p n j) ∧
        ∀ x, (tight n T p x ∧ ∀ j, p n (x n) ≤ p n j) ↔
          ∀ y, cost n T x ≤ cost n T y := by sorry

end OMA.S_mo_228740_c2
