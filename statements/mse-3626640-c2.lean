-- corrects: mse-3626640
import Mathlib

/-!
# 五组大解如何由穷举搜索得到

原题 https://math.stackexchange.com/questions/3626640 质疑当时的计算机能否用穷举找到这五组解。
Beukers 在《Getaltheorie》第 13 章第 124 页记述，筹备 1993 年 Utrecht Fermatdag 时，
他的计算机找到四组，Zagier 的计算机随后找到第五组。Pomerance 在
《Computational Number Theory》第 5 节明确记载了穷举搜索这一方法。
https://webspace.science.uu.nl/~beuke106/getaltheorie/Hoofdstuk13.pdf#page=10
https://math.dartmouth.edu/~carlp/PDF/pcm.pdf#page=11

下面复现该方法的数学内容。史料未指定原程序的实现、搜索顺序或截止值。
对任意指数和高度上界，枚举两个底数，第三个底数由幂的和或绝对差开整根得到。
输出包含原方程的所有排列，每一项为 (底数, 指数)。高度指最大的幂。
正指数下，倒数和小于 1 等价于清分母后的严格不等式。

为说明计算规模，先搜索倒数和最接近 1 的两类指数。定理刻画这两类，
证明搜索的可靠性与完备性，计算开根候选数，并证明五组解均由同一轮搜索得到。
候选数计入每对底数的两次开根，不代表机器指令数或用时。
-/

namespace OMA.S_mse_3626640_c2

abbrev IsSolution (a b c m n k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m ∧ 0 < n ∧ 0 < k ∧
  Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a ∧
  n * k + m * k + m * n < m * n * k ∧ a ^ m + b ^ n = c ^ k

abbrev Equation := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

def orders {α : Type} (x y z : α) : List (α × α × α) :=
  [(x,y,z), (x,z,y), (y,x,z), (y,z,x), (z,x,y), (z,y,x)]

def bases (H q : ℕ) : List ℕ :=
  List.range' 1 (Nat.nthRoot q H)

def targets (u v : ℕ) : List ℕ :=
  [u + v, (u - v) + (v - u)]

def recover (p t : ℕ) : ℕ :=
  if p = 2 then Nat.sqrt t else Nat.nthRoot p t

def emit (H p q r y z t : ℕ) : List Equation :=
  let x := recover p t
  if x ^ p = t then
    (orders (x,p) (y,q) (z,r)).filter fun ((a,m),(b,n),(c,k)) =>
      decide (IsSolution a b c m n k ∧ c ^ k ≤ H)
  else []

def search (H p q r : ℕ) : List Equation :=
  (bases H q).flatMap fun y =>
    (bases H r).flatMap fun z =>
      (targets (y ^ q) (z ^ r)).flatMap (emit H p q r y z)

def probeCount (H q r : ℕ) : ℕ :=
  ((bases H q).map fun y =>
    ((bases H r).map fun z => (targets (y ^ q) (z ^ r)).length).sum).sum

def reciprocalSum (p q r : ℕ) : ℚ :=
  1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)

def firstPass (H : ℕ) : List Equation :=
  search H 2 3 7 ++ search H 2 3 8

theorem main :
    (∀ H p q r a b c m n k : ℕ,
      ((a,m),(b,n),(c,k)) ∈ search H p q r ↔
        (m,n,k) ∈ orders p q r ∧ IsSolution a b c m n k ∧ c ^ k ≤ H) ∧
    (∀ p q r : ℕ, 0 < p → p ≤ q → q ≤ r →
      (23 / 24 ≤ reciprocalSum p q r ∧ reciprocalSum p q r < 1 ↔
        p = 2 ∧ q = 3 ∧ (r = 7 ∨ r = 8))) ∧
    (∀ H q r : ℕ, probeCount H q r = 2 * Nat.nthRoot q H * Nat.nthRoot r H) ∧
    probeCount (10 ^ 15) 3 7 + probeCount (10 ^ 15) 3 8 = 42400000 ∧
    (∀ H : ℕ, 10 ^ 15 ≤ H →
      ((33,8),(1549034,2),(15613,3)) ∈ firstPass H ∧
      ((1414,3),(2213459,2),(65,7)) ∈ firstPass H ∧
      ((9262,3),(15312283,2),(113,7)) ∈ firstPass H ∧
      ((17,7),(76271,3),(21063928,2)) ∈ firstPass H ∧
      ((43,8),(96222,3),(30042907,2)) ∈ firstPass H) := by
  sorry

end OMA.S_mse_3626640_c2
