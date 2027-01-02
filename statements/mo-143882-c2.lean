-- corrects: mo-143882
import Mathlib

/-!
# 三正则简单图中长度为顶点数一半的圈

原题 https://mathoverflow.net/questions/143882

设 n = 2k。对所有这样的图给出 (99/50)^k 的极值上界。
由于 99/50 < 2，相对于圈空间计数，指数底数严格下降。
-/

namespace OMA.S_mo_143882_c2

variable {n : ℕ} (G : SimpleGraph (Fin n))

open Classical in
/-- 从 v 出发，避开已访问顶点集合 S 的下一步选择。 -/
noncomputable def moves (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  G.neighborFinset v \ S

/-- 从 v 再走 m 步的简单路径，列表只记录 v 之后的顶点。
每次递归把当前顶点加入禁用集合。 -/
noncomputable def paths (S : Finset (Fin n)) (v : Fin n) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | m + 1 => (moves G S v).biUnion fun w =>
      (paths (insert v S) w m).image (List.cons w)

open Classical in
/-- 每条简单路径若能以一条边回到起点，就给出一个有起点和方向的圈。
每个无向 k 圈有 k 个起点和两个方向。简单图没有长度小于 3 的圈。 -/
noncomputable def halfCycles (k : ℕ) (H : SimpleGraph (Fin (2 * k))) : ℕ :=
  if k < 3 then 0 else
    (∑ v : Fin (2 * k), ((paths H ∅ v (k - 1)).filter fun l =>
      ∃ w, l.getLast? = some w ∧ H.Adj w v).card) / (2 * k)

open Classical in
theorem main :
    ∀ k : ℕ, ∀ G : SimpleGraph (Fin (2 * k)),
      (∀ v, (G.neighborFinset v).card = 3) →
      (halfCycles k G : ℝ) ≤ (99 / 50 : ℝ) ^ k := by
  sorry

end OMA.S_mo_143882_c2
