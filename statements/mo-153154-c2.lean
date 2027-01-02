-- corrects: mo-153154
import Mathlib

namespace OMA.S_mo_153154_c2

/-!
原题 https://mathoverflow.net/questions/153154 询问这种混合性质的文献背景。
Mixon 在评论中指出了 graph discrepancy 这一检索方向。这里给出与已有概念的
精确联系。Conlon、Fox、Sudakov 在《Erdős-Hajnal-type theorems in hypergraphs》
第 2 节第 5 页给出了 Graham、Rödl、Ruciński 的 bi-(ε, ρ)-density 定义，
也讨论了图与补图同时满足该性质的情形。
https://www.its.caltech.edu/~dconlon/hypergraph-erdos-hajnal.pdf#page=5

下文把相对门槛 ε|V| 写成绝对门槛 k。具体的尺度函数 ρ(k) 来自原题；
并不主张文献已经单独命名或研究了这一特定函数。另一个结论定量化了
Tao 在原帖评论中指出的障碍，即固定 C 后满足条件的图的阶有统一上界。
-/

variable {V : Type}

open scoped Classical in
/-- 在不交的两侧之间，每条边由唯一一个有序对表示。 -/
noncomputable def crossing (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ((S ×ˢ T).filter fun p => G.Adj p.1 p.2).card

/-- Mixon 的原始条件，包括大小不同的两侧和空集。 -/
def mixing (G : SimpleGraph V) (C : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T →
    |crossing G S T - (S.card : ℝ) * T.card / 2| ≤
      C * Real.sqrt ((S.card : ℝ) * T.card * max (S.card : ℝ) (T.card : ℝ))

/-- 两侧都至少有 k 个顶点时，跨边密度至少为 ρ。 -/
def biDense (G : SimpleGraph V) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ S T : Finset V, Disjoint S T → k ≤ S.card → k ≤ T.card →
    ρ * ((S.card : ℝ) * T.card) ≤ crossing G S T

/-- 原性质恰好等价于图与补图在所有正整数尺度上满足给定的 bi-density 下界。
任取 k > 4C²，过大的图必有两侧均至少为 k 的全满或全空跨边集。 -/
theorem main : ∀ (C : ℝ), 0 < C → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (mixing G C ↔ ∀ k : ℕ, 0 < k →
      biDense G k (1 / 2 - C / Real.sqrt k) ∧
      biDense Gᶜ k (1 / 2 - C / Real.sqrt k)) ∧
    (mixing G C → ∀ k : ℕ, 4 * C ^ 2 < (k : ℝ) →
      Fintype.card V ≤ 2 * k + 2 ^ (2 * k) * (k - 1)) := by
  sorry

end OMA.S_mo_153154_c2
