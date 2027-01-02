-- corrects: mo-455218
import Mathlib

/-!
MathOverflow 455218  https://mathoverflow.net/questions/455218

原题允许高效生成前 m 位。这里给出一个更具体的存在命题，要求有固定的 64 位种子，
由下述有界算法统一生成所有前缀。每轮交换两种比特的角色。当前标记和前一轮标记
各覆盖一族窗口，遍历只处理剩余的词。另证没有任何正阶的循环 de Bruijn 块能作首段。

第 k+1 阶先从 2^k 个长为 k 的词建表，再执行至多 2^(k+1) 步。每步对表做常数次
查找或删除，另有对长为 O(k) 的词的操作。即便用线性扫描和二次建表，按输出长度 m
计仍为多项式时间。各轮规模按倍数增长，最后一轮的步数上界不超过 2m+64。
-/

namespace OMA.S_mo_455218_c2

abbrev Word := List Bool

def run (b : Bool) (k : ℕ) : Word := List.replicate k b

def words : ℕ → Finset Word
  | 0 => {[]}
  | k+1 => (words k).image (false :: ·) ∪ (words k).image (true :: ·)

def eligible (w : Word) : Bool :=
  decide (2 ≤ w.count true) &&
    !(decide (w.dropLast.count false = 1) && decide (w.head? = w.getLast?))

def out (k : ℕ) (b : Bool) := (words k).filter fun v => eligible (v ++ [b])

def edges (k : ℕ) :=
  (out k false).image (· ++ [false]) ∪ (out k true).image (· ++ [true])

def lastExit (v : Word) : Bool :=
  decide (v.count true = 1 ∨ (v.count true = 2 ∧ v.reverse.take 2 = [true,false]) ∨
    (v.head? = some false ∧ v.count false = 1))

def walk : ℕ → Finset Word → Word → Word
  | 0, _, _ => []
  | f+1, r, v =>
    let a := lastExit v
    let b := if v ++ [!a] ∈ r then !a else a
    if v ++ [b] ∈ r then b :: walk f (r.erase (v ++ [b])) (v.tail ++ [b])
    else []

def root (k : ℕ) := run false (k-1) ++ [true]

def marker (k : ℕ) := run false k ++ [true] ++ run false k ++ [true]

def block (k : ℕ) := marker k ++ walk (2^(k+1)) (edges k) (root k)

def colour : ℕ → Bool → Bool
  | 0 => id
  | t+1 => fun b => colour t (!b)

def build (seed : Word) : ℕ → Word
  | 0 => seed
  | t+1 => build seed t ++ (block (t+5)).map (colour t)

def initial (B : ℕ → Bool) (m : ℕ) : Word := (List.range m).map B

def rounds (m : ℕ) := Nat.log 2 m + 1 - 6

/-- 从块内任意位置出发，允许循环读过末端。 -/
def deBruijn (n : ℕ) (u : Word) : Prop :=
  u.length = 2^n ∧ ∀ w : Word, w.length = n →
    ∃ i < u.length, ((u ++ u).drop i).take n = w

theorem main : ∃ B : ℕ → Bool,
    (∀ n : ℕ, ∀ w : Word, w.length = n → w <:+: initial B (2^(n+1))) ∧
    (∃ seed : Word, seed.length = 64 ∧
      (∀ t : ℕ, initial B (2^(t+6)) = build seed t) ∧
      ∀ m : ℕ, m ≤ 2^(rounds m + 6) ∧ 2^(rounds m + 6) ≤ 2*m + 64 ∧
        initial B m = (build seed (rounds m)).take m) ∧
    (∀ n : ℕ, 0 < n → ¬ deBruijn n (initial B (2^n))) := by sorry

end OMA.S_mo_455218_c2
