-- corrects: oeis-a152959
import Mathlib

/-!
# OEIS A152959

Paul Leopardi 在 https://oeis.org/A152959 中给出四字母情形，并在
https://oeis.org/A152139 中定义相关类及提出字母表大小的猜想。
对两个不同的等长词，转置交换两项互相关，交换两词则同时交换两项
自相关与两项互相关。这里分别用两对无序数据和整个矩阵轨道计数。
-/

namespace OMA.S_oeis_a152959_c2

abbrev Word (m q : ℕ) := Fin m → Fin q
abbrev Bits (m : ℕ) := Fin m → Bool

/-- 位移为 s 时，X 从 s 起的后缀是否等于 Y 的等长前缀。 -/
def cor {m q : ℕ} (X Y : Word m q) (s : Fin m) : Bool :=
  decide (∀ i j : Fin m, i.val = s.val + j.val → X i = Y j)

/-- 按行存储 2 × 2 相关矩阵的四个二进制向量。 -/
abbrev CorrMatrix (m : ℕ) := Bits m × Bits m × Bits m × Bits m

def corrMatrix {m q : ℕ} (X Y : Word m q) : CorrMatrix m :=
  (cor X X, cor X Y, cor Y X, cor Y Y)

def attained (m q : ℕ) : Set (CorrMatrix m) :=
  {M | ∃ X Y : Word m q, X ≠ Y ∧ corrMatrix X Y = M}

/-- 依次列出原矩阵、转置、交换两词、交换后转置。 -/
def orbit {m : ℕ} (M : CorrMatrix m) : Set (CorrMatrix m) :=
  let (xx, xy, yx, yy) := M
  {(xx, xy, yx, yy), (xx, yx, xy, yy), (yy, yx, xy, xx), (yy, xy, yx, xx)}

/-- A152139 对大小为 q 的字母表所作的相关类计数。 -/
noncomputable def b (m q : ℕ) : ℕ := (orbit '' attained m q).ncard

/-- 分别记录自相关和互相关的无序对，保留重复项。 -/
def unorderedPairs {m : ℕ} (M : CorrMatrix m) : Sym2 (Bits m) × Sym2 (Bits m) :=
  let (xx, xy, yx, yy) := M
  (s(xx, yy), s(xy, yx))

/-- A152959 对四字母表上不同词对的计数。 -/
noncomputable def a (m : ℕ) : ℕ := (unorderedPairs '' attained m 4).ncard

theorem main : ∀ m : ℕ, 1 ≤ m → a m = b m 4 ∧ ∀ q : ℕ, 4 < q → b m q = a m := by
  sorry

end OMA.S_oeis_a152959_c2
