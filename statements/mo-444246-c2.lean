-- corrects: mo-444246
import Mathlib

/-!
# Cataland 正部分的面与负参数 Narayana 分拆多项式
https://mathoverflow.net/questions/444246
参见 Stump–Thomas–Williams, Cataland §7, Fig. 25 与 Copeland 在
https://mathoverflow.net/questions/441724 给出的 Lagrange 系数公式。

采用 A 型的多边形模型。给凸 (mn+2) 边形的顶点依次编号 0,…,mn+1，
正部分禁用经过 0 的对角线。其余允许的弦为 (ma+r,mb+r+1)，
0 ≤ a < b < n，1 ≤ r ≤ m。对应线性 Coxeter 顺序中第 m+1-r 份
反射表的 (a+1,b+1)。面是无交剖分，区域的边数为 mj+2。

以下用平面对偶树的先序遍历记录剖分。从 0 相邻的两条固定边开始，
根区域 j 留下 mj 个有序边位。其余每个边位或为外边（0），或通过
一条弦接到新区域 j，展开 mj+1 个有序边位。逐个处理最左边位，
所以字中每个子树所跨的连续外边唯一确定对应弦的两个端点。
最后一条外边固定，存储时省去。正字母组成 n 的分拆，字母数为 k
时有 k-1 条弦。全为 1 即 (m+2) 角剖分，给出极大面。
-/
namespace OMA.S_mo_444246_c2

def orders (p : List ℕ) : Finset (List ℕ) := p.permutations.toFinset

def slots (m j : ℕ) : ℕ := if j = 0 then 0 else m * j + 1

def fill (m : ℕ) : ℕ → List ℕ → Prop
  | s, [] => s = 0
  | s, j :: w => 0 < s ∧ fill m (s - 1 + slots m j) w

def face (m : ℕ) : List ℕ → Prop
  | [] => False
  | j :: w => 0 < j ∧ fill m (m * j) (w ++ [0])

noncomputable def faces (m n : ℕ) (p : List ℕ) : Finset (List ℕ) := by
  classical
  exact (orders (List.replicate (m*n-1) 0 ++ p)).filter (face m)

/-- 分拆 p 对应的有符号系数。令 U = ∑ uⱼ xʲ，取
[xⁿ](1+U)^(1-mn)/(1-mn) 的 k 次项。U^k 中该单项式的重数是
p 的不同排列数。约去 1-mn 后的公式在 mn = 1 也适用。 -/
def narayana (m n : ℕ) (p : List ℕ) : ℚ :=
  (-1 : ℚ) ^ (p.length - 1) * (m*n+p.length-2).choose (p.length-1) *
    (orders p).card / p.length

/-- 按外边顺序记录在遇到该边前连续打开的区域数，即同一顶点处的扇长。
最后省去的外边在 mn > 1 时扇长为零。 -/
def fanWord (b : List ℕ) : List ℕ :=
  b.flatMap fun j => List.replicate j 1 ++ [0]

noncomputable def family (m n : ℕ) (b : List ℕ) : Finset (List ℕ) := by
  classical
  exact (faces m n (List.replicate n 1)).filter fun w => ∃ v ∈ orders b, fanWord v = w

abbrev Chord := ℕ × ℕ

/-- 弦按左端点递增，同一起点时长弦在前。后一条弦要么在右侧，
要么真包含在前一条弦的区间内，允许共端点。 -/
def before (d e : Chord) : Prop :=
  d.2 ≤ e.1 ∨ (d.1 ≤ e.1 ∧ e.2 ≤ d.2 ∧ e ≠ d)

def diagram (m x y : ℕ) (D : List Chord) : Prop :=
  (∀ d ∈ D, x ≤ d.1 ∧ d.2 ≤ y ∧ ∃ j : ℕ, 0 < j ∧ d.2 = d.1 + m*j + 1) ∧
  D.Pairwise before

/-- 在从 x 到 y 的边界链上展开 s 个边位。画弦 (x,z) 后，
先在弦内展开 mj+1 个边位，再从 z 继续处理同层的剩余边位。 -/
inductive Plot (m : ℕ) : ℕ → ℕ → ℕ → List ℕ → List Chord → Prop
  | done (x) : Plot m x x 0 [] []
  | side {x y s v B} : Plot m (x+1) y s v B → Plot m x y (s+1) (0 :: v) B
  | cut {x z y s j u v A B} : 0 < j →
      Plot m x z (m*j+1) u A → Plot m z y s v B →
      Plot m x y (s+1) (j :: (u ++ v)) ((x,z) :: (A ++ B))

def depicts (m n : ℕ) (w : List ℕ) (D : List Chord) : Prop :=
  ∃ j v, w = j :: v ∧ 0 < j ∧ Plot m 1 (m*n+1) (m*j) (v ++ [0]) D

/-- 以弦集包含为序的极大面。 -/
def facet (m n : ℕ) (D : List Chord) : Prop :=
  diagram m 1 (m*n+1) D ∧
    ∀ E, diagram m 1 (m*n+1) E → D ⊆ E → E ⊆ D

/-- 任意正 m、n 下逐单项式计数所有面，给出对角项的极大面公式，
并将极大面按无序扇长分族。每族的排列数除以 mn-1 即为该族的大小。
mn = 1 时只有一个三角形，已由对角项计数。最后三项给出所有维度
的双向图谱，并确认对角项恰好对应按弦集包含定义的极大面。 -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    (∀ p : List ℕ, p.sum = n → 0 ∉ p →
      narayana m n p = (-1 : ℚ) ^ (p.length - 1) * (faces m n p).card) ∧
    n * (faces m n (List.replicate n 1)).card = (m*n+n-2).choose (n-1) ∧
    (1 < m*n →
      (∀ w ∈ faces m n (List.replicate n 1),
        ∃ b, b.length = m*n-1 ∧ b.sum = n ∧ w ∈ family m n b) ∧
      (∀ w b c, w ∈ family m n b → w ∈ family m n c → b.Perm c) ∧
      (∀ b : List ℕ, b.length = m*n-1 → b.sum = n →
        (m*n-1) * (family m n b).card = (orders b).card)) ∧
    (∀ p : List ℕ, p.sum = n → 0 ∉ p → ∀ w ∈ faces m n p,
      ∃! D, depicts m n w D ∧ diagram m 1 (m*n+1) D ∧ D.length + 1 = p.length) ∧
    (∀ D, diagram m 1 (m*n+1) D →
      ∃! w, depicts m n w D ∧ ∃ p : List ℕ, p.sum = n ∧ 0 ∉ p ∧ w ∈ faces m n p) ∧
    (∀ D, facet m n D ↔ ∃ w ∈ faces m n (List.replicate n 1), depicts m n w D) := by sorry

end OMA.S_mo_444246_c2
