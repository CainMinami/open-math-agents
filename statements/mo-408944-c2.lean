-- corrects: mo-408944
import Mathlib

/-!
MathOverflow 408944, H. A. Helfgott.
原题询问当高次顶点关联的箭头很多时，能否提高已知的线性下界。
这里给出增长阶意义下的否定答案。即使逐点平衡，n 和 N/n 也可以同时
任意大，而每个连通集的出边界都至多为 5n。此结论不讨论最优常数。
N 按端点计数，两个端点均在 H 中的箭头计两次。
-/

namespace OMA.S_mo_408944_c2

open Finset

theorem main :
    ∀ k : ℕ, ∃ (V E : Type) (fv : Fintype V) (fe : Fintype E) (de : DecidableEq V)
      (G : SimpleGraph V) (da : DecidableRel G.Adj) (src dst : E → V),
      G.Connected ∧
      (∀ e, G.Adj (src e) (dst e)) ∧
      (∀ v w, Relation.ReflTransGen (fun a b => ∃ e, src e = a ∧ dst e = b) v w) ∧
      (∀ v, #{e : E | src e = v} = #{e : E | dst e = v}) ∧
      let H := univ.filter (fun v => 3 ≤ G.degree v)
      let n := #H
      let N := ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v})
      k ≤ n ∧ 0 < n ∧ k * n ≤ N ∧
      ∀ S : Set V, (G.induce S).Connected →
        Nat.card {e : E // src e ∈ S ∧ dst e ∉ S} ≤ 5 * n := by sorry

end OMA.S_mo_408944_c2
