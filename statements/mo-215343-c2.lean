-- corrects: mo-215343
import Mathlib

/-!
MathOverflow 215343. 用所有取值为 1 的位置表示一个二进制串，位置从 0 开始。
长度为 n 的第 i 个窗口分为 [i,n) 和 [n,n+i) 两段。
当 16^k ≤ n < 16^(k+1) 时，最大独立集大小在 2^(k²) 与 2^(128k²)
之间，即其对数的增长阶为 Θ((log n)²)。
-/

namespace OMA.S_mo_215343_c2

def countArray (n : ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  (s.filter fun x => i ≤ x ∧ x < n).card +
  (s.filter fun x => n ≤ x ∧ x < n + i).card

def Match (n : ℕ) (s t : Finset ℕ) : Prop :=
  ∀ i < n, countArray n s i ≤ 2 * countArray n t i ∧
    countArray n t i ≤ 2 * countArray n s i

def Independent (n : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (∀ s ∈ S, s ⊆ Finset.range (2 * n - 1)) ∧
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ Match n s t

theorem main :
    ∀ k n : ℕ, 1 ≤ k → 16 ^ k ≤ n → n < 16 ^ (k + 1) →
      ∃ M : ℕ, IsGreatest {m | ∃ S, Independent n S ∧ S.card = m} M ∧
        2 ^ (k * k) ≤ M ∧ M ≤ 2 ^ (128 * k * k) := by
  sorry

end OMA.S_mo_215343_c2
