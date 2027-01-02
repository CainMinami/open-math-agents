-- corrects: mo-214373
import Mathlib

/-!
# 有非平均序列的最小有限群
https://mathoverflow.net/questions/214373

给出对任意 n 都适用的有限算法。Ilya Bogdanov 评论中的二元向量构造
只用来界定置换的作用域。枚举 n 个置换，在同一个点上检查所有二步路径，
再对置换集做固定轮数的乘积运算，取最小得分。算法不需要群的分类表。

若 B 含单位元，令 D = B / B。更新为 D D B 时，或者得到子群，
或者新集合至少含有两个不交的 B 的平移。因此只需对数轮更新。
任何得分最小的元组都直接给出一个最小群的全部元素。枚举本身代价很高。
-/

namespace OMA.S_mo_214373_c2

open scoped Pointwise

def NonAveraging {G : Type} [Group G] {n : ℕ} (x : Fin n → G) : Prop :=
  ∀ i j k, ¬ (i = j ∧ j = k) → x i ^ 2 ≠ x j * x k

def degreeBound (n : ℕ) : ℕ := 3 ^ Nat.clog 2 n

abbrev Moves (n : ℕ) := Fin n → Equiv.Perm (Fin (degreeBound n))

def passes {n : ℕ} (p : Moves n) : Bool :=
  decide (∃ a, ∀ i j k, p i (p i a) = p j (p k a) → i = j ∧ j = k)

def expand {G : Type} [Group G] [DecidableEq G] (B : Finset G) : Finset G :=
  let D := B / B
  D * D * B

def products {n : ℕ} (p : Moves n) : Finset (Equiv.Perm (Fin (degreeBound n))) :=
  expand^[Nat.log 2 (degreeBound n / max 1 n) + 1] (insert 1 (Finset.univ.image p))

/-- 未通过路径检查的元组得分严格大于已知上界。 -/
def score {n : ℕ} (p : Moves n) : ℕ :=
  if passes p then (products p).card else degreeBound n + 1

def minOrder (n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (score (n := n))

theorem main :
    ∀ n : ℕ,
      IsLeast {m : ℕ | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (x : Fin n → G),
        NonAveraging x ∧ Fintype.card G = m} (minOrder n) ∧
      2 * n - 1 ≤ minOrder n ∧ minOrder n ≤ degreeBound n ∧
      ∀ p : Moves n, score p = minOrder n →
        ∃ H : Subgroup (Equiv.Perm (Fin (degreeBound n))),
          (∀ g, g ∈ H ↔ g ∈ products p) ∧ Nat.card H = minOrder n ∧
          ∃ x : Fin n → H, (∀ i, (x i : Equiv.Perm _) = p i) ∧ NonAveraging x := by sorry

end OMA.S_mo_214373_c2
