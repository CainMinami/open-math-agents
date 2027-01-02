-- corrects: oeis-a274000
import Mathlib

/-!
# OEIS A274000（Jaroslav Krizek）
https://oeis.org/A274000

原猜想中的全称条件本身可由幂差整除直接推出。本版同时验证条目列出的
八个数均满足全称条件，并确定截至第五项的完整初段，排除其间的所有遗漏。
后三个数只断言属于该数列，不断言它们的序号。
-/

namespace OMA.S_oeis_a274000_c2

def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1 ∧ p ∣ 4 ^ n - 1

def AllPowers (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1 ∧ ∀ k : ℕ, p ∣ (4 ^ k) ^ n - 1

theorem main :
    (∀ p : ℕ, IsTerm p ↔ AllPowers p) ∧
    (∀ p : ℕ, p ≤ 148997 → (AllPowers p ↔ p ∈ [5, 17, 257, 65537, 148997])) ∧
    (∀ p : ℕ, p ∈ [405458497, 3497539601, 139251776898727937] → AllPowers p) := by
  sorry

end OMA.S_oeis_a274000_c2
