-- corrects: mo-233932
import Mathlib

/-!
Tom Solberg, https://mathoverflow.net/questions/233932 (CC BY-SA 3.0).

采用标准树前缀超度量。沿 decomposeFin 递归分解置换，从小到大读取各阶
插入位置。距离是从首次分歧到末尾的位数。半径 r 的球恰好固定前 n-r 位。
下述等价给出任意预算的精确判据，特别地取 m = ⌊a n⌋ ≥ 1 时，
m! 个不同中心的最优覆盖半径恰为 n-m。
-/

namespace OMA.S_mo_233932_c2

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def parent {n : ℕ} (x : P (n+1)) : P n :=
  (Equiv.Perm.decomposeFin x).2

def prefixDist : {n : ℕ} → P n → P n → ℕ
  | 0, _, _ => 0
  | _n+1, x, y => if x = y then 0 else prefixDist (parent x) (parent y) + 1

def feasible (n K r : ℕ) : Prop :=
  ∃ C : Finset (P n), C.card = K ∧ ∀ x : P n, ∃ y ∈ C, prefixDist x y ≤ r

theorem main :
    (∀ (n : ℕ) (x y z : P n),
      (prefixDist x y = 0 ↔ x = y) ∧ prefixDist x y = prefixDist y x ∧
      prefixDist x z ≤ max (prefixDist x y) (prefixDist y z)) ∧
    (∀ n K r : ℕ, feasible n K r ↔ (n-r).factorial ≤ K ∧ K ≤ n.factorial) ∧
    (∀ n m : ℕ, 1 ≤ m → m ≤ n → ∀ r : ℕ, feasible n m.factorial r ↔ n-m ≤ r) := by
  sorry

end OMA.S_mo_233932_c2
