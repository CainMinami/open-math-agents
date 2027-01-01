-- corrects: mo-39255
import Mathlib

/-!
https://mathoverflow.net/questions/39255

原帖的显式核满足 f(-x) = -conj(f(x))，在原点连续延拓为 it。
因此实系数下的具体 Toeplitz 项是斜 Hermitian。第一部分允许任意
Toeplitz 系数，也涵盖文字描述中的 Hermitian 情形。第二部分按原式求值。

有限维公式只用一份按位移排列的多项式。每轮每行用一次多项式乘法、
一个行和和逐点乘法，最后读出一个带符号的系数。无需可逆性。
网格起点和步长任意，步长 1 给出整数指标。原帖未指定连续极限的
区间与归一化。这里取 [0,L) 的等距网格，给出原行列式的模的上界，
以及无需额外归一化就趋于零的一组充分条件。
-/

namespace OMA.S_mo_39255_c2
noncomputable section
open Complex Polynomial Filter
open scoped Topology ComplexConjugate

variable {n : ℕ}

def structured (d v : Fin n → ℂ) (c : ℤ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if i = j then d j else 0) + v j + c ((i.val : ℤ) - j.val)

def symbol (n : ℕ) (c : ℤ → ℂ) : ℂ[X] :=
  ∑ r ∈ Finset.range (2 * n + 1), monomial r (c ((n : ℤ) - r))

/-- 用卷积同时给出一行的全部输出，取次数 n 到 2n-1 的系数。 -/
def applyRow (d v : Fin n → ℂ) (p : ℂ[X]) (w : Fin n → ℂ) : Fin n → ℂ :=
  let q := (∑ k : Fin n, monomial k.val (w k)) * p
  let s := ∑ k, w k
  fun j => w j * d j + s * v j + q.coeff (n + j.val)

def sweep (d v : Fin n → ℂ) (p : ℂ[X]) (F : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i =>
    applyRow d v p (fun k =>
      if i = k then -(∑ r ∈ Finset.Ioi i, F r r) else if i < k then F i k else 0)

/-- Bird 递推的卷积形式，初值为各单位行向量的像。 -/
def value (n : ℕ) (d v : Fin n → ℂ) (c : ℤ → ℂ) : ℂ :=
  match n with
  | 0 => 1
  | m + 1 =>
    let p := symbol (m + 1) c
    let F := Matrix.of fun i => applyRow d v p (fun k => if i = k then 1 else 0)
    (-1 : ℂ) ^ m * (sweep d v p)^[m] F 0 0

def kernel (t x : ℝ) : ℂ :=
  if x = 0 then I * t else (exp (I * (↑(x * t) : ℂ)) - 1) / x

def grid (a h : ℝ) (i : Fin n) : ℝ := a + h * i.val

def G (n : ℕ) (a h α β t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    (if i = j then (grid a h i : ℂ) + I * α else 0) +
      β * kernel t (grid a h j + α) - β * kernel t (grid a h i - grid a h j)

theorem main :
    (∀ (n : ℕ) (d v : Fin n → ℂ) (c : ℤ → ℂ),
      (structured d v c).det = value n d v c) ∧
    ∀ (α β t : ℝ), 0 < t →
      (∀ x : ℝ, kernel t (-x) = -conj (kernel t x)) ∧
      (∀ x y : ℝ, ‖kernel t x - kernel t y‖ ≤ t^2 * |x - y|) ∧
      (∀ (n : ℕ) (a h : ℝ),
        (G n a h α β t).det = value n
          (fun i => (grid a h i : ℂ) + I * α)
          (fun j => β * kernel t (grid a h j + α))
          (fun k => -β * kernel t (h * k))) ∧
      (∀ (m : ℕ) (L : ℝ), 0 < L →
        ‖(G (m+1) 0 (L / (m+1 : ℝ)) α β t).det‖ ≤
          ((L + |α|) + (m+1 : ℝ) * (2 * |β| * t)) *
            (2 * (L + |α|) + |β| * t^2 * L)^m) ∧
      (∀ L : ℝ, 0 < L → 2 * (L + |α|) + |β| * t^2 * L < 1 →
        Tendsto (fun m : ℕ => (G (m+1) 0 (L / (m+1 : ℝ)) α β t).det) atTop (𝓝 0)) := by
  sorry

end
end OMA.S_mo_39255_c2
