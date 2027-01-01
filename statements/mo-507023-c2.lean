-- corrects: mo-507023
import Mathlib

/-!
MathOverflow 507023, Tighter bounds on the Expectation of a Supremum over all Markov Kernels.
对整个函数空间取均匀平均，等价于各初始上下文独立抽取均匀目标词。
对任意正平台给出指数上界，同时给出趋于零的倒数阶界，两者均对 m 一致。
-/
namespace OMA.S_mo_507023_c2

abbrev Word (q k : ℕ) := Fin k → Fin q

abbrev Targets (q m n : ℕ) := Word q m → Word q n

/-- A transition row for each length-`m` context. -/
structure Kernel (q m : ℕ) where
  prob : Word q m → Fin q → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  row_sum : ∀ x, ∑ a, prob x a = 1

/-- Append a letter and keep the last `m` letters. -/
def shift {q m : ℕ} (x : Word q m) (a : Fin q) : Word q m := fun i ↦
  if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else a

noncomputable def pathProb {q m : ℕ} (P : Kernel q m) :
    {n : ℕ} → Word q m → Word q n → ℝ
  | 0, _, _ => 1
  | n + 1, x, y => P.prob x (y 0) * pathProb P (n := n) (shift x (y 0)) (Fin.tail y)

noncomputable def kernelScore {q m n : ℕ} (P : Kernel q m) (Y : Targets q m n) : ℝ :=
  (∑ x, pathProb P x (Y x)) / (Fintype.card (Word q m) : ℝ)

noncomputable def optimalScore {q m n : ℕ} (Y : Targets q m n) : ℝ :=
  ⨆ P : Kernel q m, kernelScore P Y

noncomputable def expectedScore (q m n : ℕ) : ℝ :=
  (∑ Y : Targets q m n, optimalScore Y) / (Fintype.card (Targets q m n) : ℝ)

theorem main :
    ∀ q : ℕ, 2 ≤ q → ∃ K : ℝ, 0 < K ∧
      (∀ m n : ℕ, (n : ℝ) * expectedScore q m n ≤ K) ∧
      ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ m n : ℕ, expectedScore q m n ≤ b + ρ ^ n := by
  sorry

end OMA.S_mo_507023_c2
