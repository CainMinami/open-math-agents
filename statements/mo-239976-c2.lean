-- corrects: mo-239976
import Mathlib

/-!
# 用隔离区间和多项式判定实代数数的有理线性无关性

输入的多项式按升幂给出，可在高次端补零至同一长度。依次运行
`trial` 于自然数 0, 1, …，遇到第一个 `some` 就返回其中的布尔值。
每轮仅使用有限枚举和整数、有理数运算。实根只出现在正确性规格中。
主定理同时要求搜索会停止且返回值正确，true 表示线性无关。
-/

namespace OMA.S_mo_239976_c2

open Polynomial

def specifiedRoot (p : ℚ[X]) (lo hi : ℚ) (x : ℝ) : Prop :=
  Irreducible p ∧ (lo : ℝ) < x ∧ x < (hi : ℝ) ∧ aeval x p = 0 ∧
    ∀ y : ℝ, (lo : ℝ) < y → y < (hi : ℝ) → aeval y p = 0 → y = x

def value {m : ℕ} (p : Fin m → ℚ) (t : ℚ) : ℚ :=
  ∑ j, p j * t ^ (j : ℕ)

def intValue {m : ℕ} (p : Fin m → ℤ) (t : ℤ) : ℤ :=
  ∑ j, p j * t ^ (j : ℕ)

def bound {d : ℕ} (f : Fin (d+1) → ℤ) : ℕ :=
  2 ^ d * ∑ j, (f j).natAbs

def unpack {d B : ℕ} (u : Fin (d+1) → Fin (2*B+1)) (i : Fin (d+1)) : ℤ :=
  ((u i).val : ℤ) - B

/-- 用因子系数界枚举所有潜在分解，在 2d+1 个整点核对乘积。 -/
def factorTest {d : ℕ} (f : Fin (d+1) → ℤ) : Bool :=
  decide (∀ u v : Fin (d+1) → Fin (2 * bound f + 1),
    (∀ r : Fin (2*d+1), intValue f r.val =
      intValue (unpack u) r.val * intValue (unpack v) r.val) →
    (∀ j, j.val ≠ 0 → unpack u j = 0) ∨ (∀ j, j.val ≠ 0 → unpack v j = 0))

def lower {d : ℕ} (g : Fin d → ℚ) (a b : ℚ) : ℚ :=
  ∑ j, min (g j * a ^ (j : ℕ)) (g j * b ^ (j : ℕ))

def upper {d : ℕ} (g : Fin d → ℚ) (a b : ℚ) : ℚ :=
  ∑ j, max (g j * a ^ (j : ℕ)) (g j * b ^ (j : ℕ))

/-- 检验共同生成元的多项式、变号区间、各坐标多项式及整除商。 -/
def rootTest {n m d k : ℕ} (p : Fin n → Fin m → ℚ) (lo hi : Fin n → ℚ)
    (f : Fin (d+1) → ℤ) (a b : ℚ) (g : Fin n → Fin d → ℚ)
    (h : Fin n → Fin k → ℚ) : Bool :=
  decide (0 < d ∧ f (Fin.last d) = 1 ∧ 0 ≤ a ∧ a ≤ b ∧
    value (fun j => f j) a * value (fun j => f j) b ≤ 0 ∧
    (∀ i, lo i < lower (g i) a b ∧ upper (g i) a b < hi i) ∧
    (∀ i, ∀ r : Fin (m*d+d+k+1), value (p i) (value (g i) r.val) =
      value (fun j => f j) r.val * value (h i) r.val)) && factorTest f

/-- 无关时给出右逆，相关时给出非零关系。 -/
def rankTest {n d : ℕ} (g : Fin n → Fin d → ℚ)
    (L : Fin d → Fin n → ℚ) (c : Fin n → ℚ) (ans : Bool) : Bool :=
  if ans then decide (∀ i j, ∑ r, g i r * L r j = if i = j then 1 else 0)
  else decide ((∃ i, c i ≠ 0) ∧ ∀ r, ∑ i, c i * g i r = 0)

abbrev Certificate (n : ℕ) :=
  Σ d k : ℕ, (Fin (d+1) → ℤ) × ℚ × ℚ × (Fin n → Fin d → ℚ) ×
    (Fin n → Fin k → ℚ) × (Fin d → Fin n → ℚ) × (Fin n → ℚ) × Bool

def trial {n m : ℕ} (p : Fin n → Fin m → ℚ) (lo hi : Fin n → ℚ) (s : ℕ) :
    Option Bool :=
  match Encodable.decode (α := Certificate n) s with
  | none => none
  | some ⟨_, _, f, a, b, g, h, L, c, ans⟩ =>
    if rootTest p lo hi f a b g h && rankTest g L c ans then some ans else none

/-- 顺序搜索第一个成功的编号。终止证明在运行时被擦除。 -/
def search {n m : ℕ} (p : Fin n → Fin m → ℚ) (lo hi : Fin n → ℚ)
    (halt : ∃ s, (trial p lo hi s).isSome = true) : Bool :=
  (trial p lo hi (Nat.find halt)).get (Nat.find_spec halt)

theorem main : ∀ (n m : ℕ) (p : Fin n → Fin m → ℚ) (lo hi : Fin n → ℚ) (x : Fin n → ℝ),
    (∀ i, specifiedRoot (ofFn m (p i)) (lo i) (hi i) (x i)) →
    (∃ s, (trial p lo hi s).isSome = true) ∧
    (∀ halt, search p lo hi halt = true ↔ LinearIndependent ℚ x) := by sorry

end OMA.S_mo_239976_c2
