-- corrects: oeis-a356731
import Mathlib

/-!
# OEIS A356731 的导子猜想

https://oeis.org/A356731 和 https://oeis.org/A356730 的下标都从 1 开始。
对非零整数 k，用 Tate 算法和 Ogg 公式定义有理数域上 Mordell 曲线的导子。
算法只需处理 y² = x³ + k 这一族，包含剩余特征 2 和 3 的情形。

参考 J. H. Silverman, Advanced Topics in the Arithmetic of Elliptic Curves,
IV.9 (Tate's algorithm) 和 IV.11 (Ogg's formula)。
-/

namespace OMA.S_oeis_a356731_c2

/-- y² = x³ + k 的整系数 Weierstrass 模型。 -/
def mordell (k : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, k⟩

/-- 将旧坐标写成 (X + r, Y + t)。 -/
def translate (W : WeierstrassCurve ℤ) (r t : ℤ) : WeierstrassCurve ℤ :=
  (⟨1, r, 0, t⟩ : WeierstrassCurve.VariableChange ℤ) • W

/-- Tate 算法在素数 p 处给出的极小模型和特殊纤维的几何不可约分支数。

先除去 p 的六次方因子。因 c₄ = 0，坏约化必为加性约化。
在 3 处沿 x 平移，在 2 处沿 y 平移，使奇点位于原点。
通过 II、III、IV 的判别后，只有在 2 处可能还需沿 y 平移 2。
此时辅助三次式为 T³ + a₆/p³，故只有可分和三重根两种情况。
三重根在 p ≠ 3 时必为零。在 3 处利用 Frobenius 为恒等映射求根。
最后一次缩放只可能发生在 p = 2 且 k 除去六次方因子后形如
16u、u ≡ 1 (mod 4) 时。缩放后 a₃ = 1，判别式为奇数。 -/
def tateModel (k : ℤ) (p : ℕ) : WeierstrassCurve ℤ × ℕ :=
  let q : ℤ := p
  let b := k / q ^ (6 * (padicValNat p k.natAbs / 6))
  let E := mordell b
  if ¬ q ∣ E.Δ then (E, 1) else
  let W := translate E (if p = 3 then (-b) % q else 0) (if p = 2 then b % q else 0)
  if ¬ q ^ 2 ∣ W.a₆ then (W, 1) else
  if ¬ q ^ 3 ∣ W.b₈ then (W, 2) else
  if ¬ q ^ 3 ∣ W.b₆ then (W, 3) else
  let V := translate W 0 (if p = 2 then q * ((W.a₆ / q ^ 2) % q) else 0)
  let c := V.a₆ / q ^ 3
  if ¬ q ∣ 27 * c ^ 2 then (V, 5) else
  let U := translate V (if p = 3 then q * ((-c) % q) else 0) 0
  if ¬ q ^ 5 ∣ U.b₆ then (U, 7) else
  let T := translate U 0 (if p = 2 then q ^ 2 * ((U.a₆ / q ^ 4) % q) else 0)
  if ¬ q ^ 4 ∣ T.a₄ then (T, 8) else
  if ¬ q ^ 6 ∣ T.a₆ then (T, 9) else
  (⟨T.a₁ / q, T.a₂ / q ^ 2, T.a₃ / q ^ 3, T.a₄ / q ^ 4, T.a₆ / q ^ 6⟩, 1)

/-- Ogg 公式 fₚ = vₚ(Δ_min) + 1 − mₚ。 -/
def localExponent (k : ℤ) (p : ℕ) : ℕ :=
  let data := tateModel k p
  padicValNat p data.1.Δ.natAbs + 1 - data.2

/-- 原模型判别式的素因子包含所有坏约化素数。 -/
def conductor (k : ℤ) : ℕ :=
  ∏ p ∈ (mordell k).Δ.natAbs.primeFactors, p ^ localExponent k p

/-- A356731 对应负常数项。 -/
def a (n : ℕ) : ℕ := conductor (-(n : ℤ))

/-- A356730 对应正常数项。 -/
def a356730 (n : ℕ) : ℕ := conductor (n : ℤ)

theorem main : ∀ n : ℕ, 0 < n →
    a (27 * n) = a356730 n ∧
    36 ∣ a n ∧
    (a n = 36 ↔ ∃ t : ℕ, 0 < t ∧ n = 27 * t ^ 6) ∧
    (a n = 108 ↔ ∃ t : ℕ, 0 < t ∧ n = 108 * t ^ 6) ∧
    (a n = 144 ↔ ∃ t : ℕ, 0 < t ∧ n = t ^ 6) ∧
    (Squarefree n → 36 * n ^ 2 ∣ a n) := by sorry

end OMA.S_oeis_a356731_c2
