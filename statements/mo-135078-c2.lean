-- corrects: mo-135078
import Mathlib

/-!
# 任意维数的循环差指数积分

原题 https://mathoverflow.net/questions/135078

用 N = n + 1 表示任意正整数。固定第一个坐标 x，y 为当前末端，s 为
已累加的指数。每加入一个新坐标 t，累加 a t 和边权 b |t-y|，
最后补上回到 x 的边。由此直接定义题中的 N 重迭代积分。

右侧是只用有限次算术、零判定和指数函数的求值公式。每一步保留
y ≤ x 和 x ≤ y 两个区域上的指数多项式。分段端点为 0、x、y、T，
按 x 与 y 的大小排列。零频率的分支允许参数任意重合。
-/

namespace OMA.S_mo_135078_c2

noncomputable section

def path (T : ℝ) (a b : ℂ) : ℕ → ℝ → ℝ → ℂ → ℂ
  | 0, x, y, s => Complex.exp (s + b * ↑|y - x|)
  | n + 1, x, y, s =>
      ∫ t : ℝ in 0..T, path T a b n x t (s + (a * t + b * ↑|t - y|))

/-- 单项式 c x^i exp(u x) y^j exp(v y)。 -/
structure Term where
  c : ℂ
  i : ℕ
  u : ℂ
  j : ℕ
  v : ℂ

abbrev Poly := List Term

def value (p : Poly) (x y : ℝ) : ℂ :=
  (p.map fun m => m.c * (x : ℂ)^m.i * Complex.exp (m.u * x) *
    (y : ℂ)^m.j * Complex.exp (m.v * y)).sum

/-- 对第二变量取原函数。非零频率时分部积分使次数逐次降低。 -/
def antiTerm (i : ℕ) (u v : ℂ) : ℕ → ℂ → Poly
  | 0, c =>
      if v = 0 then [⟨c, i, u, 1, 0⟩] else [⟨c / v, i, u, 0, v⟩]
  | j + 1, c =>
      if v = 0 then [⟨c / (j + 2 : ℂ), i, u, j + 2, 0⟩]
      else ⟨c / v, i, u, j + 1, v⟩ :: antiTerm i u v j (-(c / v) * (j + 1 : ℂ))

def anti (p : Poly) : Poly :=
  p.flatMap fun m => antiTerm m.i m.u m.v m.j m.c

/-- 乘以 exp(r y)。 -/
def shift (r : ℂ) (p : Poly) : Poly :=
  p.map fun m => { m with v := r + m.v }

inductive Bound where
  | fixed (t : ℝ)
  | first
  | second

def substY (d : Bound) (p : Poly) : Poly :=
  match d with
  | .fixed t => p.map fun m =>
      ⟨m.c * (t : ℂ)^m.j * Complex.exp (m.v * t), m.i, m.u, 0, 0⟩
  | .first => p.map fun m => ⟨m.c, m.i + m.j, m.u + m.v, 0, 0⟩
  | .second => p

/-- 一个区间的贡献，边权为 exp(r t + q y)。 -/
def piece (p : Poly) (r q : ℂ) (lo hi : Bound) : Poly :=
  let f := anti (shift r p)
  shift q (substY hi f ++ (substY lo f).map fun m => { m with c := -m.c })

/-- 两个分量分别对应 y ≤ x 与 x ≤ y。 -/
def kernel (T : ℝ) (a b : ℂ) : ℕ → Poly × Poly
  | 0 => ([⟨1, 0, b, 0, -b⟩], [⟨1, 0, -b, 0, b⟩])
  | n + 1 =>
    let (l, h) := kernel T a b n
    (piece l (a-b) b (.fixed 0) .second ++
     piece l (a+b) (-b) .second .first ++
     piece h (a+b) (-b) .first (.fixed T),
     piece l (a-b) b (.fixed 0) .first ++
     piece h (a-b) b .first .second ++
     piece h (a+b) (-b) .second (.fixed T))

/-- 在对角线上闭合，加入首坐标的权，再取原函数端点差。 -/
def formula (T : ℝ) (a b : ℂ) (n : ℕ) : ℂ :=
  let diag : Poly := (kernel T a b n).1.map fun m => ⟨m.c, 0, 0, m.i + m.j, m.u + m.v⟩
  let f := anti (shift a diag)
  value f 0 T - value f 0 0

theorem main : ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ a b : ℂ,
    (∫ x : ℝ in 0..T, path T a b n x x (a * x)) = formula T a b n := by sorry

end

end OMA.S_mo_135078_c2
