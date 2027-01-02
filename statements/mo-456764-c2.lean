-- corrects: mo-456764
import Mathlib

/-!
# Sylvester–Lipschitz 公式的带符号组合解释

https://mathoverflow.net/questions/456764

取 m = |a|，从 2k−1 个有序标签开始。每一步可保留一个非空奇数大小的真子集，
按原序重新编号，剥下的 2d 个标签构成一块。给这一块选一个小于 m 的上界 i，
给每个标签填一个小于 i 的字母，另附 d−1 个 m 色标记。每剥一块就翻转符号。

剩下 n = 2s+1 个标签时也可直接结束。此时加 s 个 m 色标记、一个额外标签
和两个独立的上界。原有标签都用第一个上界。额外标签若用第一个上界则取正号，
若用第二个上界则取负号。Blocks m s b 按最终符号分类，true 表示正号。
负 a 的整体符号由原式中 a 的 k+1 次幂决定。
-/

namespace OMA.S_mo_456764_c2

abbrev Word (m n : ℕ) := Σ i : Fin m, Fin n → Fin i.val

abbrev Last (m s : ℕ) (b : Bool) :=
  (Fin s → Fin m) ×
    (if b then Word m (2*s+2) × Word m 0 else Word m (2*s+1) × Word m 1)

abbrev Step (m s r : ℕ) :=
  ↥((Finset.univ : Finset (Fin (2*s+1))).powersetCard (2*r+1)) ×
    Word m (2*s+1-(2*r+1)) × (Fin (s-r-1) → Fin m)

def Blocks (m s : ℕ) (b : Bool) : Type :=
  Last m s b ⊕ (Σ r : Fin s, Step m s r.val × Blocks m r.val (!b))
termination_by s
decreasing_by exact r.isLt

theorem main : ∀ (k : ℕ), 1 ≤ k → ∀ (a : ℤ),
    (∀ b, Finite (Blocks a.natAbs (k-1) b)) ∧
    (a : ℚ) ^ (k+1) * ((a : ℚ) ^ (2*k) - 1) * bernoulli (2*k) / (2*k : ℚ) =
      (a.sign : ℚ) ^ (k+1) *
        ((Nat.card (Blocks a.natAbs (k-1) true) : ℚ) -
          Nat.card (Blocks a.natAbs (k-1) false)) := by sorry

end OMA.S_mo_456764_c2
