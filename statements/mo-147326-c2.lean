-- corrects: mo-147326
import Mathlib

/-!
# 枚举具有唯一多米诺铺砌的星凸多格骨牌

原题 https://mathoverflow.net/questions/147326 及 John Murray 的补充说明。
每个格点表示以它为左下角的闭单位方格。多格骨牌按共边连通，星心可以是
并集中的任意实点。按包围盒左下角 b 分组，取 b = (0,0) 时按平移归一化，
保留旋转和反射的区别。枚举算法只使用整数和有限集。
-/

namespace OMA.S_mo_147326_c2

abbrev Cell := ℤ × ℤ
abbrev Board := Finset Cell
abbrev Edge := Cell × Cell

/-- 将每条无向边唯一地写成向右或向上的有向边。 -/
abbrev forward (p q : Cell) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)

abbrev adjacent (p q : Cell) : Prop := forward p q ∨ forward q p

/-- 共边连通的割刻画，每个非平凡割都有一条跨割边。 -/
abbrev connected (S : Board) : Prop :=
  ∀ T ∈ S.powerset, T ≠ ∅ → T ≠ S →
    ∃ p ∈ T, ∃ q ∈ S, q ∉ T ∧ adjacent p q

abbrev corner (S : Board) (b : Cell) : Prop :=
  (∀ p ∈ S, b.1 ≤ p.1 ∧ b.2 ≤ p.2) ∧
  (∃ p ∈ S, p.1 = b.1) ∧ (∃ p ∈ S, p.2 = b.2)

def span (i : ℤ) (x : ℝ) : Prop := (i : ℝ) ≤ x ∧ x ≤ (i : ℝ) + 1

def inside (S : Board) (x y : ℝ) : Prop :=
  ∃ p ∈ S, span p.1 x ∧ span p.2 y

def star (S : Board) : Prop :=
  ∃ u v : ℝ, inside S u v ∧
    ∀ x y : ℝ, inside S x y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      inside S ((1-t)*x + t*u) ((1-t)*y + t*v)

abbrev touches (p : Cell) (e : Edge) : Prop := p = e.1 ∨ p = e.2

def tiling (S : Board) (M : Finset Edge) : Prop :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧ forward e.1 e.2) ∧
  ∀ p ∈ S, ∃! e, e ∈ M ∧ touches p e

def target (n : ℕ) (S : Board) : Prop :=
  S.card = 2*n ∧ connected S ∧ star S ∧ ∃! M, tiling S M

/-- 从各方格向候选星心移动时，所有需要跨过的边均有邻格。 -/
abbrev steps (S : Board) (a b : ℤ) : Prop :=
  ∀ p ∈ S,
    (a < p.1 → (p.1 - 1, p.2) ∈ S) ∧ (p.1 + 1 < a → (p.1 + 1, p.2) ∈ S) ∧
    (b < p.2 → (p.1, p.2 - 1) ∈ S) ∧ (p.2 + 1 < b → (p.1, p.2 + 1) ∈ S)

abbrev vertexTest (S : Board) : Prop :=
  ∃ p ∈ S, ∃ a ∈ ({p.1, p.1 + 1} : Finset ℤ), ∃ b ∈ ({p.2, p.2 + 1} : Finset ℤ), steps S a b

def edges (S : Board) : Finset Edge :=
  (S ×ˢ S).filter fun e => forward e.1 e.2

def covers (S : Board) : Finset (Finset Edge) :=
  (edges S).powerset.filter fun M => ∀ p ∈ S, (M.filter (touches p)).card = 1

def window (n : ℕ) (b : Cell) : Board :=
  ((Finset.range (2*n)).image fun i : ℕ => b.1 + (i : ℤ)) ×ˢ
    ((Finset.range (2*n)).image fun i : ℕ => b.2 + (i : ℤ))

def enumerate (n : ℕ) (b : Cell) : Finset Board :=
  ((((window n b).powersetCard (2*n)).filter (fun S => corner S b)).filter
    (fun S => connected S)).filter (fun S => decide (vertexTest S) && (covers S).card == 1)

/-- 对任意大小，给出每个位置的精确列表，且每个合格图形恰在一个列表中。 -/
theorem main : ∀ (n : ℕ) (S : Board),
    (∀ b, S ∈ enumerate n b ↔ corner S b ∧ target n S) ∧
    (target n S ↔ ∃! b, S ∈ enumerate n b) := by sorry

end OMA.S_mo_147326_c2
