-- corrects: mo-139639
import Mathlib

/-!
# 细长平行四边形的内部格点
https://mathoverflow.net/questions/139639/finding-integer-points-inside-of-a-parallelogram

采用精确实数运算、比较和 floor 的单位成本模型。四个上下边组合各调用一次
有 n 层预算的欧几里得型搜索。每层只调用一次下一层，故总运算量为 O(n+1)。
n 可取横向整数跨度加一的二进制位数。返回的候选点只需检验原来的四个严格不等式。
-/
namespace OMA.S_mo_139639_c2
noncomputable section

abbrev Pt := ℤ × ℤ
abbrev Search := ℤ → ℤ → ℝ → ℝ → ℝ → ℝ → Pt

def bottom (a b : ℝ) (x : ℤ) : ℤ := ⌊a * x + b⌋ + 1

/-- 剪切和反射后，下边斜率位于 [0,1/2]。先检查两端，再交换坐标。 -/
def step (next : Search) (l u : ℤ) (a b c d : ℝ) : Pt :=
  if (bottom a b l : ℝ) < c * l + d then (l, bottom a b l)
  else if (bottom a b u : ℝ) < c * u + d then (u, bottom a b u)
  else if a ≤ 0 ∨ c ≤ 0 then (l, bottom a b l)
  else
    let p := next (bottom a b l) (bottom a b u - 1) (1/c) (-d/c) (1/a) (-b/a)
    (p.2, p.1)

def shear (next : Search) (l u : ℤ) (a b c d : ℝ) : Pt :=
  let k := ⌊a + 1/2⌋
  let p := if a - k < 0 then
      let q := step next (-u) (-l) (-(a-k)) b (-(c-k)) d
      (-q.1, q.2)
    else step next l u (a-k) b (c-k) d
  (p.1, p.2 + k*p.1)

def search : ℕ → Search
  | 0 => fun l u a b c d =>
    if (bottom a b l : ℝ) < c*l+d then (l, bottom a b l)
    else if (bottom a b u : ℝ) < c*u+d then (u, bottom a b u)
    else (l+1, bottom a b (l+1))
  | n+1 => shear (search n)

abbrev Line := ℝ × ℝ
def val (f : Line) (x : ℤ) : ℝ := f.1*x + f.2

/-- 将整数区间限制在 f ≤ g 的一侧，两直线斜率不同。 -/
def clip (I : Pt) (f g : Line) : Pt :=
  let t := (g.2-f.2)/(f.1-g.1)
  if g.1 < f.1 then (I.1, min I.2 ⌊t⌋) else (max I.1 ⌈t⌉, I.2)

def trial (n : ℕ) (I : Pt) (f g h j : Line) : Pt :=
  let J := clip (clip I g f) h j
  search n J.1 J.2 f.1 f.2 h.1 h.2

def span (a c b₁ b₂ b₃ b₄ : ℝ) : Pt :=
  let s := (b₄-b₁)/(a-c)
  let t := (b₃-b₂)/(a-c)
  (⌊min s t⌋ + 1, ⌈max s t⌉ - 1)

def candidates (n : ℕ) (I : Pt) (f g h j : Line) : List Pt :=
  [trial n I f g h j, trial n I f g j h, trial n I g f h j, trial n I g f j h]

def inside (a c b₁ b₂ b₃ b₄ : ℝ) (p : Pt) : Prop :=
  (p.2 : ℝ) < a*p.1+b₁ ∧ a*p.1+b₂ < p.2 ∧
  (p.2 : ℝ) < c*p.1+b₃ ∧ c*p.1+b₄ < p.2

theorem main : ∀ (a c b₁ b₂ b₃ b₄ : ℝ), a ≠ c →
    let I := span a c b₁ b₂ b₃ b₄
    ∀ n : ℕ, I.2 - I.1 ≤ (2 : ℤ)^n + 1 →
    ((∃ p, inside a c b₁ b₂ b₃ b₄ p) ↔
    ∃ p ∈ candidates n I (a,b₂) (c,b₄) (a,b₁) (c,b₃), inside a c b₁ b₂ b₃ b₄ p) := by
  sorry

end
end OMA.S_mo_139639_c2
