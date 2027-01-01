-- corrects: mo-194345
import Mathlib

/-!
MathOverflow 194345（https://mathoverflow.net/questions/194345）

用 Fin n 的二元子集族表示标号简单图。按标签将顶点平分为大小为 a、b 的两组。
固定跨组边集后，含左组顶点对的三元组不可能含右组顶点对，其余三元组不含左组顶点对。
因此可以按组内边数和对应的奇三元组数分别制表，再用二维卷积合并。

每个卷积指标在所有跨组边集上至多扫描 2^(ab) · (2^choose(a,2) + 2^choose(b,2))
个部分图。对可行的 e、t，指标数和单个部分图的统计开销均为 n 的多项式，
故公式的计算量为多项式因子乘以 2^(3n²/8 + O(n))。
-/

namespace OMA.S_mo_194345_c2
open Finset

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def pairs (n : ℕ) : Family n := univ.powersetCard 2

def triples (n : ℕ) : Family n := univ.powersetCard 3

abbrev leftSide {n : ℕ} (s : Finset (Fin n)) : Prop := ∀ v ∈ s, v.val < n / 2

abbrev rightSide {n : ℕ} (s : Finset (Fin n)) : Prop := ∀ v ∈ s, n / 2 ≤ v.val

def leftEdges (n : ℕ) := (pairs n).filter leftSide
def rest (n : ℕ) := (pairs n).filter (fun s => ¬ leftSide s)
def rightEdges (n : ℕ) := (rest n).filter rightSide
def crossing (n : ℕ) := (rest n).filter (fun s => ¬ rightSide s)

abbrev usesLeft {n : ℕ} (s : Finset (Fin n)) : Prop := ∃ p ∈ leftEdges n, p ⊆ s

def oddCount {n : ℕ} (T G : Family n) : ℕ :=
  (T.filter (fun s => (G.filter (fun p => p ⊆ s)).card % 2 = 1)).card

def count (n e t : ℕ) : ℕ :=
  (((pairs n).powerset).filter (fun G => G.card = e ∧ oddCount (triples n) G = t)).card

def table {n : ℕ} (E T C : Family n) (i j : ℕ) : ℕ :=
  ∑ A ∈ E.powerset, if A.card = i ∧ oddCount T (A ∪ C) = j then 1 else 0

def formula (n e t : ℕ) : ℕ :=
  ∑ C ∈ (crossing n).powerset,
    if C.card ≤ e then
      ∑ i ∈ range (e - C.card + 1), ∑ j ∈ range (t + 1),
        table (leftEdges n) ((triples n).filter usesLeft) C i j *
        table (rightEdges n) ((triples n).filter (fun s => ¬ usesLeft s)) C
          (e - C.card - i) (t - j)
    else 0

theorem main : ∀ n e t : ℕ, count n e t = formula n e t := by
  sorry

end OMA.S_mo_194345_c2
