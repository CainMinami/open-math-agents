-- corrects: oeis-a321321
import Mathlib

/-!
OEIS A321321, https://oeis.org/A321321, Peter Kagey 的二进制重量猜想。
官方表 https://oeis.org/A321321/b321321.txt 第 31 项确为 87。
按条目中 13 的例子，允许前导零和不切分，多种切法得到同一个幂只计一次。
-/

namespace OMA.S_oeis_a321321_c2

/-- 从右向左枚举连续非空分块。每个间隙可切开，也可把新位并入首块。 -/
def partitions : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | d :: ds => (partitions ds).flatMap fun blocks =>
    match blocks with
    | [] => [[[d]]]
    | b :: bs => [[d] :: b :: bs, (d :: b) :: bs]

/-- 每块按高位在前的二进制读数，再将各块相加。 -/
def sums (n : ℕ) : List ℕ :=
  (partitions (Nat.digits 2 n).reverse).map fun blocks =>
    (blocks.map fun b => b.foldl (fun x d => 2 * x + d) 0).sum

/-- 不同指数对应不同的二次幂。 -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ∃! k : ℕ, 2 ^ k ∈ sums n

theorem main : ∀ n : ℕ, IsTerm n → n ≠ 1 → n ≠ 31 →
    (Nat.digits 2 n).sum = 2 ∨ (Nat.digits 2 n).sum = 3 := by sorry

end OMA.S_oeis_a321321_c2
