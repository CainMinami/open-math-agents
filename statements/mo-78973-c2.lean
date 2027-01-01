-- corrects: mo-78973
import Mathlib

/-!
MathOverflow 78973. 按题面中连通性对加边封闭的约定，大小为保留的边数，
所有子图保留全部顶点。删边集的大小则是另一种反向编号。
用 Fin n 标号有限简单图，每条无向边按小端点在前存储。
连通性用每个非平凡割都有跨边刻画。直接计算最优下界，无需 h 向量。
-/

namespace OMA.S_mo_78973_c2

open Finset

def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2

def connected {n : ℕ} (E : Finset (Fin n × Fin n)) : Bool :=
  decide (0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
    ∃ e ∈ E, (e.1 ∈ S ↔ e.2 ∉ S))

def N {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) : ℕ :=
  ((E.powersetCard k).filter fun F => connected F).card

def values (i j t : ℕ) : Finset ℕ :=
  (range (2 * j + 2)).biUnion fun n =>
    (((edges n).powerset.filter fun E => connected E = true ∧ N E j = t).image
      fun E => N E i)

def bound (i j t : ℕ) : ℕ :=
  if h : (values i j t).Nonempty then (values i j t).min' h else 0

theorem main : ∀ i j : ℕ, i < j → ∀ (n : ℕ) (E : Finset (Fin n × Fin n)),
    E ⊆ edges n → connected E = true →
    bound i j (N E j) ≤ N E i ∧
    ∃ (m : ℕ) (H : Finset (Fin m × Fin m)), m ≤ 2 * j + 1 ∧
      H ⊆ edges m ∧ connected H = true ∧ N H j = N E j ∧
      N H i = bound i j (N E j) := by sorry

end OMA.S_mo_78973_c2
