-- corrects: mo-459627
import Mathlib

/-!
# 无限传递扩张图中诱导球的边扩张

原题 https://mathoverflow.net/questions/459627

对所有正整数半径和所有中心给出一般上界。设环境图的边等周常数至少为 a > 0，
球有 n 个顶点，则球内 Cheeger 常数至多为 (d - a) ⌈n/2⌉ / (n - 1)，
其中 n ≥ (1 + a/d)^r。这里用一个满足上界的非空小侧直接表述，不取下确界。

原题猜测的指数衰减即使允许常数依赖于图也不成立。取两棵三正则树的
笛卡尔积，得到一个含四边形的六正则 Cayley 图。对任意中心和 r ≥ 1，
球内 Cheeger 常数介于 1 / (80 (r+1)) 与 96 / r 之间。
对每个 C > 0 和 0 < q < 1，从某个半径起，所有合格割的比值都超过 C q^r。
这不判定所有此类图的球内扩张是否趋于零。
-/

namespace OMA.S_mo_459627_c2

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- 从单点开始逐次加入全部邻点，得到闭球。 -/
def ball (o : V) : ℕ → Finset V
  | 0 => {o}
  | r + 1 => ball o r ∪ (ball o r).biUnion (fun v => G.neighborFinset v)

variable [DecidableRel G.Adj]

/-- 诱导子图的有向边，每条无向边计两次。 -/
def arcs (B : Finset V) : Finset (V × V) :=
  (B ×ˢ B).filter fun p => G.Adj p.1 p.2

/-- 球内由 S 指向 B ∖ S 的边，每条割边只计一次。 -/
def cut (B S : Finset V) : Finset (V × V) :=
  (arcs G B).filter fun p => p.1 ∈ S ∧ p.2 ∉ S

def smallSide (B S : Finset V) : Prop :=
  S ⊆ B ∧ S.Nonempty ∧ 2 * S.card ≤ B.card

/-- d 正则图中，d |S| 减去内部有向边数恰为环境边界大小。 -/
def expander (d : ℕ) (a : ℝ) : Prop :=
  G.Connected ∧ (∀ v, (G.neighborFinset v).card = d) ∧
  (∀ u v, ∃ φ : G ≃g G, φ u = v) ∧
  ∀ S : Finset V, ((arcs G S).card : ℝ) + a * S.card ≤ (d : ℝ) * S.card

theorem main :
    (∀ (V : Type) [Infinite V] [DecidableEq V] (G : SimpleGraph V)
        [G.LocallyFinite] [DecidableRel G.Adj] (d : ℕ) (a : ℝ),
      3 ≤ d → 0 < a → expander G d a → ∀ (o : V) (r : ℕ), 1 ≤ r →
      let B := ball G o r
      (1 + a / d) ^ r ≤ (B.card : ℝ) ∧
      ∃ S : Finset V, smallSide B S ∧ S.card = B.card / 2 ∧
        ((cut G B S).card : ℝ) / S.card ≤
          ((d : ℝ) - a) * (B.card - S.card : ℝ) / (B.card - 1 : ℝ)) ∧
    (∃ (V : Type) (_ : Infinite V) (_ : DecidableEq V) (_ : Group V)
        (G : SimpleGraph V) (_ : G.LocallyFinite) (_ : DecidableRel G.Adj),
      expander G 6 2 ∧ (∀ g x y : V, G.Adj (g * x) (g * y) ↔ G.Adj x y) ∧
      ∀ o : V,
        (∀ r : ℕ, 1 ≤ r →
          (∀ S : Finset V, smallSide (ball G o r) S →
            S.card ≤ 80 * (r + 1) * (cut G (ball G o r) S).card) ∧
          ∃ S : Finset V, smallSide (ball G o r) S ∧
            r * (cut G (ball G o r) S).card ≤ 96 * S.card) ∧
        ∀ C q : ℝ, 0 < C → 0 < q → q < 1 →
          ∃ N : ℕ, ∀ r ≥ N, ∀ S : Finset V, smallSide (ball G o r) S →
            C * q ^ r < ((cut G (ball G o r) S).card : ℝ) / S.card) := by sorry

end OMA.S_mo_459627_c2
