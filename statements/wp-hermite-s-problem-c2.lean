-- corrects: wp-hermite-s-problem
import Mathlib

namespace OMA.S_wp_hermite_s_problem_c2

/-!
Hermite 的问题（任意次数版本，见 https://lefttosolve.com/p/wp-hermite-s-problem）。

这里给出一种多项式二分展开。每位代表一个有理系数多项式和一个有理区间。
第 k 位用输入的前 k+1 个二进制截断值，依自然数顺序搜索首个通过检验的码。
检验只用有理运算和有限循环，不需要输入的最小多项式。解码时从该区间出发，
按多项式在中点的符号二分 k 次，所得左端点与输入的误差至多为 3 · 2^(-k)。

检验随精度累积，依次排除不吻合的区间和能写为两个低次因子之积的多项式。
因此最小码单调不减，最终周期等价于最终稳定。稳定码的两端收敛到同一个根。
反之，不可约多项式在实根处可选取正导数的符号，局部二分便能一直追踪这个根。
-/

open Polynomial

def EventuallyPeriodic (a : ℕ → ℕ) : Prop :=
  ∃ N p : ℕ, 0 < N ∧ 0 < p ∧ ∀ i ≥ N, a (i + p) = a i

def HasDegree (d : ℕ) (x : ℝ) : Prop :=
  ∃ p : ℚ[X], Irreducible p ∧ p.natDegree = d ∧ aeval x p = 0

def scale (j : ℕ) : ℚ := (1 / 2 : ℚ) ^ j

noncomputable def sample (x : ℝ) (j : ℕ) : ℚ :=
  (⌊x / (scale j : ℝ)⌋ : ℚ) * scale j

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Model (d : ℕ) := Vec (d + 1) × ℚ × ℚ

/-- 无效码的最高次系数为零，必在首项检验时排除。 -/
def readModel (d c : ℕ) : Model d :=
  (Encodable.decode (α := Model d) c).getD (0, 0, 0)

def entry {n : ℕ} (v : Vec n) (i : ℕ) : ℚ :=
  if h : i < n then v ⟨i, h⟩ else 0

def value {n : ℕ} (v : Vec n) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, entry v i * q ^ i

/-- 第 i 对次数小于 d 的多项式。无效码给出零积，不能分解候选的非零多项式。 -/
def factors (d i : ℕ) : Vec d × Vec d :=
  (Encodable.decode (α := Vec d × Vec d) i).getD (0, 0)

/-- 用系数卷积比较候选多项式与第 i 个乘积。 -/
def differs {d : ℕ} (v : Vec (d + 1)) (i : ℕ) : Bool :=
  let f := factors d i
  decide (∃ r : Fin (2 * d + 1), entry v r ≠
    ∑ t ∈ Finset.HasAntidiagonal.antidiagonal r.val, entry f.1 t.1 * entry f.2 t.2)

def bisect {n : ℕ} (v : Vec n) (ab : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => ab
  | j + 1 =>
    let u := bisect v ab j
    let m := (u.1 + u.2) / 2
    if value v m < 0 then (m, u.2) else (u.1, m)

/-- 以随精度趋零的误差检验区间端点的符号，并检验两端与输入的距离。 -/
def closeAt {d : ℕ} (M : Model d) (s : ℕ → ℚ) (j : ℕ) : Bool :=
  let u := bisect M.1 M.2 j
  decide (|u.1 - s j| ≤ 2 * scale j ∧ |u.2 - s j| ≤ 2 * scale j ∧
    value M.1 u.1 ≤ scale j ∧ -scale j ≤ value M.1 u.2)

def passes (d : ℕ) (s : ℕ → ℚ) (k c : ℕ) : Bool :=
  let M := readModel d c
  decide (entry M.1 d ≠ 0 ∧ M.2.1 ≤ M.2.2 ∧
    ∀ j : Fin (k + 1), differs M.1 j = true ∧ closeAt M s j = true)

/-- 只需第 k 位及其位置即可得到第 k 个有理逼近。 -/
def convergent (d k c : ℕ) : ℚ :=
  let M := readModel d c
  (bisect M.1 M.2 k).1

theorem main :
    ∀ d : ℕ, ∃ a : ℝ → ℕ → ℕ,
      (∀ x k, IsLeast {c | passes d (sample x) k c = true} (a x k)) ∧
      (∀ x k, |(convergent d k (a x k) : ℝ) - x| ≤ 3 * (scale k : ℝ)) ∧
      Function.Injective a ∧
      ∀ x, EventuallyPeriodic (a x) ↔ HasDegree d x := by
  sorry

end OMA.S_wp_hermite_s_problem_c2
