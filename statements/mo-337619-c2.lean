-- corrects: mo-337619
import Mathlib

/-!
原题 https://mathoverflow.net/questions/337619

每个宿主节点可以闲置或归属一个需求节点。归属相同的节点合并容量。
每条需求边使用两组之间的全部宿主边，非负边权保证这样不会损失容量。
每次扫描所有单点改派，选择总罚分最低的一步，仅在严格改善时执行。
罚分为零表示成功，正分局部极小仅表示此次搜索停滞。
-/
namespace OMA.S_mo_337619_c2

structure Network (n : ℕ) where
  graph : SimpleGraph (Fin n)
  decAdj : DecidableRel graph.Adj
  node : Fin n → ℚ
  link : Fin n → Fin n → ℚ
  link_symm : ∀ x y, link x y = link y x
  link_nonneg : ∀ x y, 0 ≤ link x y

instance {n} (B : Network n) : DecidableRel B.graph.Adj := B.decAdj

abbrev Plan (n m : ℕ) := Fin m → Option (Fin n)
abbrev Task (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

variable {n m : ℕ}

def bundle (f : Plan n m) (a : Fin n) :=
  Finset.univ.filter fun b => f b = some a

def crossing (B : Network m) (f : Plan n m) (a c : Fin n) :=
  ((bundle f a).product (bundle f c)).filter fun p => B.graph.Adj p.1 p.2

def Valid (A : Network n) (B : Network m) (f : Plan n m) : Prop :=
  (∀ a c, a ≠ c → Disjoint (bundle f a) (bundle f c)) ∧
  (∀ a, (bundle f a).Nonempty ∧ A.node a < ∑ b ∈ bundle f a, B.node b) ∧
  (∀ a c, a < c → A.graph.Adj a c →
    (crossing B f a c).Nonempty ∧
    A.link a c < ∑ p ∈ crossing B f a c, B.link p.1 p.2)

/- 空组罚 102 分。非空但未达标时，按相对缺口分档，等于需求仍罚 1 分。 -/
def penalty (size : ℕ) (demand supply : ℚ) : ℕ :=
  if size = 0 then 102 else if demand < supply then 0 else
    1 + min 100 ⌊100 * (demand - supply) / (1 + |demand|)⌋₊

def cost (A : Network n) (B : Network m) (f : Plan n m) : Task n → ℕ
  | .inl a => penalty (bundle f a).card (A.node a) (∑ b ∈ bundle f a, B.node b)
  | .inr (a,c) =>
    if a < c ∧ A.graph.Adj a c then
      penalty (crossing B f a c).card (A.link a c)
        (∑ p ∈ crossing B f a c, B.link p.1 p.2)
    else 0

def loss (A : Network n) (B : Network m) (f : Plan n m) :=
  ∑ t, cost A B f t

def moves (n m : ℕ) :=
  (List.finRange m).flatMap fun b =>
    (none :: (List.finRange n).map some).map fun a => (b, a)

def best (A : Network n) (B : Network m) (f : Plan n m) :
    List (Fin m × Option (Fin n)) → Plan n m
  | [] => f
  | (b,a) :: xs =>
    let g := best A B f xs
    let h := Function.update f b a
    if loss A B h < loss A B g then h else g

def descend (A : Network n) (B : Network m) : ℕ → Plan n m → Plan n m
  | 0, f => f
  | k+1, f =>
    let g := best A B f (moves n m)
    if loss A B g < loss A B f then descend A B k g else f

def heuristic (A : Network n) (B : Network m) : Plan n m :=
  let start : Plan n m := fun _ => none
  descend A B (loss A B start) start

theorem main : ∀ {n m : ℕ} (A : Network n) (B : Network m),
    let f := heuristic A B
    (loss A B f = 0 ↔ Valid A B f) ∧
    (∀ b a, loss A B f ≤ loss A B (Function.update f b a)) ∧
    loss A B f ≤ loss A B (fun _ => none) ∧
    loss A B (fun _ => none) ≤ 102 * (n + n * n) := by
  sorry

end OMA.S_mo_337619_c2
