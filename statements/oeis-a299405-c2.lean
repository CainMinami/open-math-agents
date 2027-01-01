-- corrects: oeis-a299405
import Mathlib

/-!
OEIS A299405, Clark Kimberling, https://oeis.org/A299405
沿用原表的零基下标 n，将猜想中线性式的轮次解释为 m = n + 1。
每次选择后，游标以下的正整数都已用过，只需检查此前各轮的和。
连续跳过的不同整数至多有 sums.length 个，因此扫描到该距离就足够。
初始游标为 1，首轮依次取出 1, 2, 3, 4。
-/

namespace OMA.S_oeis_a299405_c2

def scan (sums : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r + 1 => if sums.contains k then scan sums (k + 1) r else k

def leastNew (sums : List ℕ) (k : ℕ) : ℕ := scan sums k sums.length

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def draw (k : ℕ) (sums : List ℕ) : Row :=
  let a := leastNew sums k
  let b := leastNew sums (a + 1)
  let c := leastNew sums (b + 1)
  let d := leastNew sums (c + 1)
  ⟨a, b, c, d, a + b + c + d⟩

def state : ℕ → ℕ × List ℕ
  | 0 => (1, [])
  | n + 1 =>
    let (k, sums) := state n
    let row := draw k sums
    (row.d + 1, row.e :: sums)

def round (n : ℕ) : Row := draw (state n).1 (state n).2

theorem main : ∀ n : ℕ,
    let m : ℤ := (n : ℤ) + 1
    let x := round n
    (17*m - 11 - 4*x.a ∈ Set.Icc (0 : ℤ) 4) ∧
    (17*m - 7 - 4*x.b ∈ Set.Icc (0 : ℤ) 4) ∧
    (17*m - 3 - 4*x.c ∈ Set.Icc (0 : ℤ) 3) ∧
    (17*m + 1 - 4*x.d ∈ Set.Icc (0 : ℤ) 3) ∧
    (17*m - 5 - x.e ∈ Set.Icc (0 : ℤ) 3) := by sorry

end OMA.S_oeis_a299405_c2
