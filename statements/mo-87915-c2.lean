-- corrects: mo-87915
import Mathlib

/-!
MathOverflow 87915, Roland Bacher.

用中国剩余定理的坐标表示模 n 的单位 Cayley 图。每个 p^e 分量
分成低位和其余位，两点相邻当且仅当每个分量的低位都不同。
这就是完全等部多部图的直积。任意给定的三角形都包含在相同数目的
四点完全图中，下面计算这个数。三个顶点无需构成等差数列。
-/

namespace OMA.S_mo_87915_c2

abbrev Vertex (n : ℕ) :=
  (p : ↥n.primeFactors) → Fin p.val × Fin (p.val ^ (n.factorization p.val - 1))

def Adj {n : ℕ} (x y : Vertex n) : Prop :=
  ∀ p, (x p).1 ≠ (y p).1

theorem main : ∀ n : ℕ, 3 ≤ n → Odd n →
    Fintype.card (Vertex n) = n ∧
    (∃ a b c : Vertex n, Adj a b ∧ Adj b c ∧ Adj c a) ∧
    ∀ a b c : Vertex n, Adj a b → Adj b c → Adj c a →
      (Nat.card {x : Vertex n // Adj x a ∧ Adj x b ∧ Adj x c} : ℚ) =
        (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - 3 / (p : ℚ)) := by
  sorry

end OMA.S_mo_87915_c2
