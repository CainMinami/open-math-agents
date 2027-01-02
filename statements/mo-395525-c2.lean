-- corrects: mo-395525
import Mathlib

/-!
# Coxeter 群上 ShortLex 以外的全序

原题 https://mathoverflow.net/questions/395525 询问文献中实际研究过的其他全序。
一个肯定答案是 Robert Nicolaides 和 Peter Rowley 的 deletion order（删除序）。
他们为有限 Coxeter 群的 Elnitsky 铺砌研究这一序，定义本身也适用于无限群。
见 *The deletion order and Coxeter groups*, J. Algebra 677 (2025), 215–236，
https://doi.org/10.1016/j.jalgebra.2025.03.041 ，亦见 https://arxiv.org/abs/2407.07881
的定义 2.2、4.1、4.2 及推论 4.5。

用 Fin n 按给定顺序编号全部简单反射。下文证明删除正规形唯一存在，
删除序是细化 Bruhat 序的良序，并在 A₃ 上给出与任何 ShortLex 相反的长度比较。
-/

namespace OMA.S_mo_395525_c2

variable {n : ℕ}

/-- 按从大到小的顺序处理字母。按当前字母分块，保留空块，先比块数，
再递归比较首个不同的块。所有字母处理完时只剩空字，基例的比较无须打破平局。 -/
def compareBlocks : List (Fin n) → List (Fin n) → List (Fin n) → Prop
  | [] => List.Shortlex (· < ·)
  | i :: rest => InvImage (List.Shortlex (compareBlocks rest)) (List.splitOn i)

/-- 字上的删除序。 -/
def wordLT (a b : List (Fin n)) : Prop :=
  compareBlocks (List.finRange n).reverse a b

variable {M : CoxeterMatrix (Fin n)} {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- 表示 w 的约化字。 -/
def ReducedFor (w : W) (a : List (Fin n)) : Prop :=
  cs.IsReduced a ∧ cs.wordProd a = w

/-- 在全部约化表示中按删除序取最小者。 -/
def Normal (w : W) (a : List (Fin n)) : Prop :=
  ReducedFor cs w a ∧ ∀ b, ReducedFor cs w b → ¬ wordLT b a

/-- 通过删除正规形比较群元素。 -/
def deletionLT (u v : W) : Prop :=
  ∃ a b, Normal cs u a ∧ Normal cs v b ∧ wordLT a b

/-- 严格 Bruhat 序的子字判据，子字允许不连续。 -/
def bruhatLT (u v : W) : Prop :=
  u ≠ v ∧ ∀ b, ReducedFor cs v b → ∃ a, ReducedFor cs u a ∧ a.Sublist b

theorem main :
    (∀ (r : ℕ) (C : CoxeterMatrix (Fin r)) (G : Type) [Group G] (s : CoxeterSystem C G),
      (∀ w, ∃! a, Normal s w a) ∧
      IsWellOrder G (deletionLT s) ∧
      ∀ u v, bruhatLT s u v → deletionLT s u v) ∧
    (let s := (CoxeterMatrix.A 3).toCoxeterSystem
     let u := s.simple 0 * s.simple 1
     let v := s.simple 2
     deletionLT s u v ∧ s.length v < s.length u) := by sorry

end OMA.S_mo_395525_c2
