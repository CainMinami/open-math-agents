-- corrects: mo-301381
import Mathlib

/-!
# 按同构类生成 klatsch，证明总工作量关于输出规模为多项式

Lisa Vibbert, https://mathoverflow.net/questions/301381

原题未规定效率标准。这里采用 OutputP，即总工作量以输入规模和输出代表数
的多项式为界。此结论不保证多项式延迟，也不保证指数在实践中足够小。

每轮分区由等价关系的非对角部分表示，两个方向都保留。Meets 恢复完整关系，
因此也能恢复单元素块。按原题的定义，允许所有人同属一块，也允许独立地加入
或省略全为单元素块的一轮。后者由布尔位记录，n 为 0 或 1 时也适用。

每条无序边的颜色表示两端相遇的唯一轮次。解码后直接对轮次集合做顶点重标号，
因此颜色的名称不会影响同构判定。
-/
namespace OMA.S_mo_301381_c2

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)
abbrev Schedule (n : ℕ) := Finset (Round n)
abbrev Code (n : ℕ) := Bool × (Edge n → Edge n)

variable {n : ℕ}

def Meets (r : Round n) (i j : Fin n) : Prop := i = j ∨ (i,j) ∈ r

instance (r : Round n) (i j : Fin n) : Decidable (Meets r i j) := by
  unfold Meets
  infer_instance

def ValidRound (r : Round n) : Prop :=
  (∀ i : Fin n, (i,i) ∉ r) ∧
  (∀ i j : Fin n, Meets r i j → Meets r j i) ∧
  (∀ i j k : Fin n, Meets r i j → Meets r j k → Meets r i k)

instance (r : Round n) : Decidable (ValidRound r) := by
  unfold ValidRound
  infer_instance

def Once (K : Schedule n) (i j : Fin n) : Prop :=
  ∃ r ∈ K, (i,j) ∈ r ∧ ∀ s ∈ K, (i,j) ∈ s → s = r

instance (K : Schedule n) (i j : Fin n) : Decidable (Once K i j) := by
  unfold Once
  refine @Finset.decidableExistsAndFinset _ K _ (fun r => ?_)
  exact @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset

def IsKlatsch (K : Schedule n) : Prop :=
  (∀ r ∈ K, ValidRound r) ∧ ∀ i j : Fin n, i ≠ j → Once K i j

instance (K : Schedule n) : Decidable (IsKlatsch K) := by
  unfold IsKlatsch
  exact @instDecidableAnd _ _ Finset.decidableDforallFinset inferInstance

def relabel (σ : Equiv.Perm (Fin n)) (K : Schedule n) : Schedule n :=
  K.image fun r => r.image fun e => (σ e.1, σ e.2)

def Iso (K L : Schedule n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), relabel σ K = L

def key (i j : Fin n) : Edge n := (min i j, max i j)

def edges (n : ℕ) : Round n := Finset.univ.filter fun e => e.1 ≠ e.2

def row (c : Edge n → Edge n) (e : Edge n) : Round n :=
  (edges n).filter fun p => c (key p.1 p.2) = c (key e.1 e.2)

def decode (x : Code n) : Schedule n :=
  let K := (edges n).image (row x.2)
  if x.1 then insert ∅ K else K

/-- 每对不同顶点在搜索中只出现一次。 -/
def positions (n : ℕ) : List (Edge n) :=
  ((List.finRange (n*n)).map finProdFinEquiv.symm).filter fun p => p.1 < p.2

/-- 把下一条边加入已有颜色类，或用该边命名新颜色类。每个已有颜色只尝试一次。 -/
def tables : List (Edge n) → List (Edge n → Edge n)
  | [] => [id]
  | e :: es => (tables es).flatMap fun f =>
      (e :: (es.map f).dedup).map fun t => Function.update f e t

def inputs (n : ℕ) : List (Code n) :=
  (tables (positions n)).flatMap fun f => [(false, f), (true, f)]

/-- 对每个已有代表，逐一计算所有顶点置换下的比较结果。 -/
def tests (K : Schedule n) (rs : List (Schedule n)) : List Bool :=
  rs.flatMap fun L => (permsOfList (List.finRange n)).map fun σ => decide (relabel σ K = L)

/-- 每次解码并检验一个候选记一次，每次用一个置换比较两个日程也记一次，
包括失败的尝试。第二个返回值累计这两类操作的实际次数。

每次操作的成本关于 n 为多项式。表至多有 n² 项，日程至多有 n²+1 轮，
每轮至多有 n² 个有序对。合法性判定只遍历顶点和当前日程内的轮次。
生成表时每个中间节点都能延伸到叶子，深度至多 n²，每个节点只需处理
长度至多 n² 的颜色列表。生成置换时每条路径至多做 n 次交换。 -/
def scan : List (Code n) → List (Schedule n) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let (rs, w) := scan xs
    let K := decode x
    if IsKlatsch K then
      let bs := tests K rs
      (if true ∈ bs then rs else K :: rs, w + 1 + bs.length)
    else (rs, w + 1)

def generate (n : ℕ) := scan (inputs n)

/-- 任意规模下每个同构类恰好输出一次。对充分大的 n，计数器的值
由输出代表数的固定次幂控制。 -/
theorem main :
    (∀ n : ℕ, (∀ K ∈ (generate n).1, IsKlatsch K) ∧
      (generate n).1.Pairwise (fun K L => ¬ Iso K L) ∧
      (∀ K : Schedule n, IsKlatsch K → ∃! L, L ∈ (generate n).1 ∧ Iso K L)) ∧
    (∀ n : ℕ, 128 ≤ n → (generate n).2 ≤ (generate n).1.length ^ 256) := by
  sorry

end OMA.S_mo_301381_c2
