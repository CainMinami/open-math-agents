-- corrects: mo-350082
import Mathlib

/-!
原题 https://mathoverflow.net/questions/350082
在原图上做子集动态规划。每层只保留每种状态的一条代表路径。
权重可取非负实数。整数距离时可用 B = {0, ..., t} 估计规模，
算法无需枚举 B 或细分边。复杂度按尝试的单顶点扩展计，不含查表成本。
-/

namespace OMA.S_mo_350082_c2

variable {n : ℕ} {W : Type} [AddCommMonoid W] [LinearOrder W]
  (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → W) (s : Fin n) (t : W)

/-- l 表示沿 l 依次走到 s 的路径，末尾的 s 省略。 -/
def front (l : List (Fin n)) := l.headD s

def cost : List (Fin n) → W
  | [] => 0
  | v :: l => w v (front s l) + cost l

def linked : List (Fin n) → Prop
  | [] => True
  | v :: l => G.Adj v (front s l) ∧ linked l

/-- 完整环为 s → l → s，至少三条边。 -/
def IsTour (l : List (Fin n)) : Prop :=
  2 ≤ l.length ∧ (l ++ [s]).Nodup ∧ linked G s (s :: l) ∧ cost w s (s :: l) = t

def key (l : List (Fin n)) := (l.toFinset, front s l, cost w s l)

def compact {α β : Type} [DecidableEq β] (f : α → β) : List α → List α
  | [] => []
  | a :: l =>
    let r := compact f l
    if f a ∈ r.map f then r else a :: r

variable [DecidableRel G.Adj]

def allowed (v : Fin n) (l : List (Fin n)) : Prop :=
  v ∉ l ++ [s] ∧ G.Adj v (front s l) ∧ cost w s (v :: l) ≤ t

instance (v : Fin n) (l : List (Fin n)) : Decidable (allowed G w s t v l) := by
  unfold allowed
  infer_instance

def layer : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => compact (key w s) ((layer k).flatMap fun l =>
      ((List.finRange n).filter fun v => decide (allowed G w s t v l)).map (· :: l))

def tours : List (List (Fin n)) :=
  ((List.range n).flatMap (layer G w s t)).filter fun l =>
    decide (2 ≤ l.length ∧ G.Adj s (front s l) ∧ cost w s (s :: l) = t)

/-- tours 分别构造每层，包括重复构造较浅层时的所有扩展尝试。 -/
def attempts : ℕ :=
  ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, (layer G w s t k).length * n

theorem main : ∀ {W : Type} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → W) (s : Fin n) (t : W),
    (∀ u v, G.Adj u v → 0 ≤ w u v) →
    (∀ l ∈ tours G w s t, IsTour G w s t l) ∧
    (∀ l, IsTour G w s t l → ∃ r ∈ tours G w s t, key w s r = key w s l) ∧
    (∀ B : Finset W, (∀ l, (l ++ [s]).Nodup → linked G s l →
        0 ≤ cost w s l → cost w s l ≤ t → cost w s l ∈ B) →
      (∀ k, (layer G w s t k).length ≤ 2^n * (n * (B.card + 1))) ∧
      attempts G w s t ≤ n * (n * (2^n * (n * (B.card + 1)) * n))) := by sorry

end OMA.S_mo_350082_c2
