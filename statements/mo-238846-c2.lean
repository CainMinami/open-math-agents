-- corrects: mo-238846
import Mathlib

/-!
# 有限树的通用路径函数
原题 real, https://mathoverflow.net/questions/238846 (CC BY-SA 4.0)

按树上行走的本意修正条件 (*)。getVert 在路径结束后保持终点。
以下给出精确的有限容斥公式，代价是指数级展开。公式无需枚举路由函数或标号。
-/

namespace OMA.S_mo_238846_c2

open SimpleGraph Function
noncomputable section

def UniversalPath (n k : ℕ) (f : Fin k → Fin k → Fin k) : Prop :=
  ∀ T : SimpleGraph (Fin n), T.IsTree →
    ∃ h : Fin n ↪ Fin k, ∀ x y : Fin n, ∀ p : T.Walk x y, p.IsPath →
      ∀ m : ℕ, ((fun z => f z (h y))^[m]) (h x) = h (p.getVert m)

abbrev Tree (n : ℕ) := {T : SimpleGraph (Fin n) // T.IsTree}
abbrev Vertex (n : ℕ) := Tree n × Fin n

def hop {n : ℕ} (T : Tree n) (x y : Fin n) : Fin n :=
  (T.property.existsUnique_path x y).choose.getVert 1

/-- 前提是一组顶点对的合并，结论是再合并一对或禁止此前提。 -/
abbrev Rule (V : Type) := List (V × V) × Option (V × V)

open Classical in
def rules (n : ℕ) : List (Rule (Vertex n)) :=
  (Finset.univ.toList.map fun a : Tree n × {p : Fin n × Fin n // p.1 ≠ p.2} =>
    ([((a.1, a.2.val.1), (a.1, a.2.val.2))], none)) ++
  (Finset.univ.toList.map fun a : (Tree n × Fin n × Fin n) × (Tree n × Fin n × Fin n) =>
    let (T, x, y) := a.1
    let (U, u, v) := a.2
    ([((T,x), (U,u)), ((T,y), (U,v))], some ((T,hop T x y), (U,hop U u v))))

/-- 删除一条规则，减去满足前提的项，若有结论则加回同时满足结论的项。
叶子处指数是已经合并后的连通分量数。 -/
def expansion {V : Type} (k : ℕ) : List (Rule V) → List (V × V) → ℤ
  | [], e => (k : ℤ) ^ Nat.card (Quot (fun x y : V => (x,y) ∈ e))
  | (a,b) :: rs, e =>
    expansion k rs e - expansion k rs (a ++ e) +
      match b with
      | none => 0
      | some p => expansion k rs (p :: (a ++ e))

/-- 计算容斥多项式在零到所有树顶点总数（不含）之间的不同整数根个数。 -/
def answer (n : ℕ) : ℕ :=
  ((Finset.range (Nat.card (Vertex n))).filter fun k => expansion k (rules n) [] = 0).card

theorem main : ∀ n : ℕ, IsLeast {k : ℕ | ∃ f, UniversalPath n k f} (answer n) := by
  sorry

end
end OMA.S_mo_238846_c2
