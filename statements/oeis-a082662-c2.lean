-- corrects: oeis-a082662
import Mathlib

/-!
OEIS A082662 (P1) ↔ (P9), Omar E. Pol 的猜想。k = 2^m * s，s 为奇部。
按 A235791、A237591，从中心向外的整数距离 x 落在第 j 段，当且仅当
A235791(k,j) > x ≥ A235791(k,j+1)。左侧等价于 j*(j+1+2*x) ≤ 2*k。
A249223 给出各段宽度，即 A237048 的交错前缀和。偶数列 j 的命中条件
为 k ≡ j/2 (mod j)。在两侧按段长展开即 A249351 的全部 2*k-1 项。
-/

namespace OMA.S_oeis_a082662_c2

def leg (k x : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j * (j + 1 + 2*x) ≤ 2*k) k

def change (k j : ℕ) : ℤ :=
  if Even j then (if j / 2 ∣ k ∧ ¬ j ∣ k then -1 else 0)
  else if j ∣ k then 1 else 0

def width (k : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (leg k x.natAbs), change k (i+1)

/-- 以中央项为原点，存在一个峰，使峰前弱递增，峰后弱递减。 -/
def unimodal (k : ℕ) : Prop :=
  ∃ p : ℤ, p.natAbs < k ∧
    (∀ x y : ℤ, x.natAbs < k → y.natAbs < k → x ≤ y → y ≤ p → width k x ≤ width k y) ∧
    (∀ x y : ℤ, x.natAbs < k → y.natAbs < k → p ≤ x → x ≤ y → width k y ≤ width k x)

theorem main : ∀ m s : ℕ, Odd s →
    (s ^ 2 < 2 * (2 ^ m * s) ↔ unimodal (2 ^ m * s)) := by sorry

end OMA.S_oeis_a082662_c2
