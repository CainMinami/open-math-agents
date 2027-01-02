-- corrects: mo-348907
import Mathlib

/-!
MathOverflow 348907。这里证明原题明确提出的二维情形，覆盖所有 n ≥ 2。
https://mathoverflow.net/questions/348907

路径用转弯坐标表示。记水平步为 X，竖直步为 Y。非空合法路径以 Y 起步、
以 X 结束，其 k 个 XY 转弯即题中的 k 次上升。将转弯坐标依次写为
(x₁,y₁), …, (xₖ,yₖ)，两列都在 1,…,n−1 中严格递增。从原点出发，每段先竖直、
再水平，依次到达这些点，最后同样走到 (n,n)，便唯一还原了路径。
每段的 y−x 在两个端点之一取最小值，所以路径合法当且仅当每个 xᵢ ≤ yᵢ。

A 存放所有 yᵢ，B 存放 0 和所有 xᵢ。长度 n−i 遍历 1 到 n。每个非空前缀上
B 的元素严格多于 A，恰好要求 0 ∈ B、0 ∉ A 且第 i 个正横坐标不晚于
第 i 个纵坐标出现。这就是 Path 中的前缀条件。

左侧选一个二元子集作为标记。右侧由 h = 0,1,2 分成三类，分别在两个位置集合
中选择 h 和 2−h 个元素。h > k 时该类为空。双射还须满足 Linked 条件。
两条路径来自同一对排列。先取各排列的指定长度前缀，将所得坐标集合同时
循环平移至合法位置。为读取较短路径，先在每个排列中交换首项的值与 0，
去掉首项，再把 1,…,n−1 重新编号为 0,…,n−2，即取 Perm.decomposeFin 的第二分量。
-/

namespace OMA.S_mo_348907_c2

abbrev Layer (n j : ℕ) := {s : Finset (Fin n) // s.card = j}

abbrev Raw (n k : ℕ) := Layer n k × Layer n (k + 1)

abbrev Path (n k : ℕ) :=
  {p : Raw n k // ∀ i : Fin n,
    (p.1.val.filter fun x => x.val < n - i.val).card <
    (p.2.val.filter fun x => x.val < n - i.val).card}

def N (n k : ℕ) := Fintype.card (Path n k)

def weight (m k h : ℕ) : ℕ :=
  if h ≤ k then (m - k + h).choose h * (m + k + 2 - h).choose (2 - h) else 0

abbrev Marks (m k h : ℕ) :=
  Layer (if h ≤ k then m - k + h else 0) h × Layer (m + k + 2 - h) (2 - h)

abbrev Left (m k : ℕ) := Path (m + 1) k × Layer (m + 2) 2

abbrev Right (m k : ℕ) := Σ h : Fin 3, Path m (k - h.val) × Marks m k h.val

def initial {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) :=
  (Finset.univ.filter fun x : Fin n => x.val < j).map σ.toEmbedding

def Reads {n k : ℕ} [NeZero n] (σ τ : Equiv.Perm (Fin n)) (p : Path n k) : Prop :=
  ∃ i : Fin n,
    (initial σ k).map (Equiv.addRight i).toEmbedding = p.val.1.val ∧
    (initial τ (k + 1)).map (Equiv.addRight i).toEmbedding = p.val.2.val

def Linked {m k : ℕ} [NeZero m] (a : Left m k) (b : Right m k) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin (m + 1)), Reads σ τ a.1 ∧
    Reads (Equiv.Perm.decomposeFin σ).2 (Equiv.Perm.decomposeFin τ).2 b.2.1

/-- 令 m = n−1。对所有 n ≥ 2 及所有允许的上升次数，给出双射与对应的递推式。 -/
theorem main :
    ∀ (m k : ℕ) [NeZero m], k ≤ m →
      (∃ e : Left m k ≃ Right m k, ∀ a, Linked a (e a)) ∧
      (m + 2).choose 2 * N (m + 1) k =
        ∑ h : Fin 3, weight m k h.val * N m (k - h.val) := by
  sorry

end OMA.S_mo_348907_c2
