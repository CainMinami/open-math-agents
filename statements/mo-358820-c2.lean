-- corrects: mo-358820
import Mathlib

/-!
# MathOverflow 358820

https://mathoverflow.net/questions/358820

用坐标描述群概形 PGLₙ。在能取代表矩阵 M 的开集上，坐标为
T i j k l = M i j * (M⁻¹) k l，标量倍不改变坐标。以下方程也刻画一般环上的点。
确实，收缩等式使所有坐标生成单位理想（n > 0）。在某个坐标
t = T p q r s 可逆的开集上，令 M i j = T i j r s，N k l = T p q k l / t。
二阶子式为零给出 T i j k l = M i j * N k l，两个收缩等式给出 MN = NM = I。
同一 T 的任意两个分解相差可逆标量，因为在此开集上两个分解的对应因子
M p q 和 N r s 都可逆。由此得到 GLₙ 对中心标量作用的层商。
这里用于解释坐标的开集在 Spec A 上，题目要求的覆盖则在 Spec R 上，
其中 A = R((h))。由于 Spec R 拟紧且基本开集构成拓扑基，只需考虑有限基本开覆盖。
-/

namespace OMA.S_mo_358820_c2

noncomputable def laurentSeriesMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := HahnSeries.map x f
  map_one' := HahnSeries.map_one (f := f.toMonoidWithZeroHom)
  map_mul' _ _ := HahnSeries.map_mul (f := f.toNonUnitalRingHom)
  map_zero' := HahnSeries.map_zero (f := f.toZeroHom)
  map_add' _ _ := HahnSeries.map_add (f := f.toAddMonoidHom)

/-- 群概形 PGLₙ 的 A 值点所满足的方程。 -/
def IsPGLPoint {A : Type} [CommRing A] {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → A) : Prop :=
  (∀ i j k l p q r s, T i j k l * T p q r s = T i j r s * T p q k l) ∧
  (∀ i l, ∑ j, T i j j l = if i = l then 1 else 0) ∧
  (∀ k j, ∑ i, T i j k i = if k = j then 1 else 0)

/-- 先局部化系数环，再取 Laurent 级数，要求所得点有一个可逆矩阵代表。 -/
def LiftsAfterAway {R : Type} [CommRing R] {n : ℕ} (f : R)
    (T : Fin n → Fin n → Fin n → Fin n → LaurentSeries R) : Prop :=
  ∃ M : (Matrix (Fin n) (Fin n) (LaurentSeries (Localization.Away f)))ˣ,
    ∀ i j k l, laurentSeriesMap (algebraMap R (Localization.Away f)) (T i j k l) =
      M.val i j * M.inv k l

/-- 对任意正整数 n，自然映射 LGLₙ → LPGLₙ 是否在 Zariski 拓扑下局部满射？ -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
      ∀ T : Fin n → Fin n → Fin n → Fin n → LaurentSeries R, IsPGLPoint T →
        ∃ (m : ℕ) (fs : Fin m → R), Ideal.span (Set.range fs) = ⊤ ∧
          ∀ i, LiftsAfterAway (fs i) T := by sorry

end OMA.S_mo_358820_c2
