-- corrects: oeis-a005555
import Mathlib

/-!
# A005555 与 Plouffe 附录中的 A5555

现行 https://oeis.org/A005555 列出与 E₈ 有关的完整有限序列，下标为 0 至 62。
Plouffe 的 1992 年论文附录《1031 Generating Functions》A.384 页的 HIS2 A5555
却列出从 5, 14, 28 开始的格路计数，并给出题中的有理函数。
https://oeis.org/A000051/a000051_2.pdf#page=418

Guy 给 Sloane 的信第 1 页把这条对角线写作 w(m,m-6)，从 m = 6 起。
w 的含义见 Guy, Catwalks, Sandsteps and Pascal Pyramids, §2, Fig. 1。
https://oeis.org/A005555/a005555.pdf#page=2
https://cs.uwaterloo.ca/journals/JIS/VOL3/GUY/catwalks.html

这里同时确定该有理函数实际生成的无限数列，并逐项比较现行条目的全部数据。
分母的常数项为 1，因此在有理数形式幂级数中可以用乘法等式表示该生成函数。
-/

namespace OMA.S_oeis_a005555_c2

/-- 现行 A005555 的全部 63 项，只在原下标范围内定义。 -/
def e8 (i : Fin 63) : ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 25, 28, 29, 30, 31,
   32, 34, 35, 36, 37, 38, 39, 40, 56, 57, 60, 61, 62, 63, 64, 70, 84, 85, 88, 110, 111, 112,
   120, 156, 157, 159, 160, 166, 182, 184, 231, 232, 280, 399, 400, 520, 760, 1240].get i

/-- 从 0 出发，在非负整数上走 m 个单位步并终止于 x 的路径集合。
以逆序记录步子，true 向右，false 向左。终点为 0 时末步只能向左。 -/
def walks : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | m + 1, 0 => (walks m 1).image (List.cons false)
  | m + 1, x + 1 =>
      (walks m x).image (List.cons true) ∪ (walks m (x + 2)).image (List.cons false)

/-- Plouffe 的公式生成 Guy 的格路对角线，且每个可比较的系数都严格大于 E₈ 序列对应项。 -/
theorem main :
    PowerSeries.mk (fun n => ((walks (n + 6) n).card : ℚ)) * (PowerSeries.X - 1) ^ 4 =
      5 - 6 * PowerSeries.X + 2 * PowerSeries.X ^ 2 ∧
    ∀ F : PowerSeries ℚ, F * (PowerSeries.X - 1) ^ 4 =
      5 - 6 * PowerSeries.X + 2 * PowerSeries.X ^ 2 →
      ∀ i : Fin 63, (e8 i : ℚ) < PowerSeries.coeff i.val F := by
  sorry

end OMA.S_oeis_a005555_c2
