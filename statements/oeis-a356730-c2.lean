-- corrects: oeis-a356730
import Mathlib

/-!
# OEIS A356730 与 A356731

对非零整数 b，按 Ogg 公式计算 ℚ 上 y² = x³ + b 的导子。
局部约化分类取自 Voutier–Yabuta, *Lang's conjecture and sharp height
estimates for the elliptic curves y² = x³ + b*, §4, Tables 1–3
(https://arxiv.org/abs/1305.6560)。各处先用坐标缩放消去 p 的六次幂。
原题见 https://oeis.org/A356730 ，负号序列见 https://oeis.org/A356731 。
-/

namespace OMA.S_oeis_a356730_c2

/-- p 为素数，v 为 vₚ(b) 除以 6 的余数，u 为带符号的 p 进单位部分。
返回极小正则模型的几何特殊纤维的不可约分支数。 -/
def components (p v : ℕ) (u : ℤ) : ℕ :=
  if p = 2 then
    match v with
    | 0 => if u % 4 = 1 then 3 else 1  -- IV 或 II
    | 1 => 1                           -- II
    | 2 => if u % 4 = 1 then 7 else 5  -- IV* 或 I₀*
    | 3 => 5                           -- I₀*
    | 4 => if u % 4 = 1 then 1 else 9  -- I₀ 或 II*
    | _ => 9                           -- II*
  else if p = 3 then
    let cubeUnit := u % 9 = 1 ∨ u % 9 = 8
    match v with
    | 0 => if cubeUnit then 2 else 1   -- III 或 II
    | 1 => 1                           -- II
    | 2 => 3                           -- IV
    | 3 => if cubeUnit then 8 else 7   -- III* 或 IV*
    | 4 => 7                           -- IV*
    | _ => 9                           -- II*
  else
    if v = 0 then 1 else 2 * v - 1     -- I₀, II, IV, I₀*, IV*, II*

/-- Ogg 公式 fₚ = vₚ(Δ_min) + 1 - mₚ。缩放后判别式为 -432 倍系数的平方。
在 2 处若新系数 c ≡ 16 (mod 64)，极小模型为 y² + y = x³ + (c - 16)/64，
此时判别式赋值再减少 12。 -/
def conductorExponent (b : ℤ) (p : ℕ) : ℕ :=
  let e := b.natAbs.primeFactorsList.count p
  let v := e % 6
  let u := b / (p : ℤ) ^ e
  let d := 2 * v + (if p = 2 then 4 else if p = 3 then 3 else 0)
  let dMin := if p = 2 ∧ v = 4 ∧ u % 4 = 1 then d - 12 else d
  dMin + 1 - components p v u

/-- Mordell 曲线 y² = x³ + b (b ≠ 0) 的导子。只有 2、3 和 b 的素因子可能贡献。 -/
def conductor (b : ℤ) : ℕ :=
  ∏ p ∈ insert 2 (insert 3 b.natAbs.primeFactorsList.toFinset), p ^ conductorExponent b p

def a (n : ℕ) : ℕ := conductor (n : ℤ)

def a356731 (n : ℕ) : ℕ := conductor (-(n : ℤ))

theorem main : ∀ n : ℕ, 0 < n →
    a (27 * n) = a356731 n ∧
    36 ∣ a n ∧
    (a n = 36 ↔ ∃ t : ℕ, n = t ^ 6) ∧
    (a n = 108 ↔ ∃ t : ℕ, n = 4 * t ^ 6) ∧
    (a n = 144 ↔ ∃ t : ℕ, n = 27 * t ^ 6) ∧
    (Squarefree n → 36 * n ^ 2 ∣ a n) := by
  sorry

end OMA.S_oeis_a356730_c2
