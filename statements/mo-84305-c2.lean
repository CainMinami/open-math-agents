-- corrects: mo-84305
import Mathlib

/-!
原题 https://mathoverflow.net/questions/84305 未固定目标函数。
采用回答中建议的相关聚类。对不同顶点的每个有序对，有弧为正例，无弧为负例。
组内缺弧与跨组有弧各罚一分。两个方向分别计分，自环忽略。
用顶点作组标签，允许空标签和重复表示。穷举后返回所有最低代价的标记。
-/
namespace OMA.S_mo_84305_c2

variable {V : Type} [Fintype V] [DecidableEq V]

def loss (E : Finset (V × V)) (r : V → V → Prop) [DecidableRel r] : ℕ :=
  (E.filter fun e => ¬ r e.1 e.2).card +
  ((Finset.univ : Finset (V × V)).filter fun e =>
    e.1 ≠ e.2 ∧ r e.1 e.2 ∧ e ∉ E).card

def cost (E : Finset (V × V)) (f : V → V) : ℕ :=
  loss E (fun x y => f x = f y)

def cluster (E : Finset (V × V)) : Finset (V → V) :=
  let scores := Finset.univ.image (cost E)
  let best := scores.min' ⟨cost E id, Finset.mem_image_of_mem _ (Finset.mem_univ id)⟩
  Finset.univ.filter fun f => cost E f = best

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    (cluster E).Nonempty ∧
    ∀ (P : Setoid V) [DecidableRel P.r],
      (∃ f ∈ cluster E, ∀ x y, f x = f y ↔ P.r x y) ↔
      ∀ (Q : Setoid V) [DecidableRel Q.r], loss E P.r ≤ loss E Q.r := by sorry

end OMA.S_mo_84305_c2
