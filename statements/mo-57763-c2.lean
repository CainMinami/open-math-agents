-- corrects: mo-57763
import Mathlib

/-!
MathOverflow 57763, Restricted Versions of Hechler Forcing.
两个问题都用基模型中的名字表述。实数名字由逐坐标的稠密决定关系给出。
滤子名字由正成员关系的见证给出，允许进一步加强 Cohen 条件后才见证共同下界。
右侧两个判据都只涉及函数族本身。
-/

namespace OMA.S_mo_57763_c2

abbrev Baire := ℕ → ℕ
abbrev Stem := List ℕ

def digit (s : Stem) (i : ℕ) : ℕ := s[i]?.getD 0

def DirectedFamily (F : Set Baire) : Prop :=
  ∀ f g : F, ∃ h : F, f.val ≤ h.val ∧ g.val ≤ h.val

structure Cond (F : Set Baire) where
  stem : Stem
  bound : F

/-- 加强条件时保留旧词干，新填入的值严格超过旧下界。 -/
def Ext {F : Set Baire} (q p : Cond F) : Prop :=
  p.stem.length ≤ q.stem.length ∧
  (∀ i, i < p.stem.length → digit q.stem i = digit p.stem i) ∧
  p.bound.val ≤ q.bound.val ∧
  ∀ i, p.stem.length ≤ i → i < q.stem.length → p.bound.val i < digit q.stem i

structure RealName (F : Set Baire) where
  decides : ℕ → ℕ → Cond F → Prop
  persists : ∀ n k p q, Ext q p → decides n k p → decides n k q
  unique : ∀ n k l p, decides n k p → decides n l p → k = l
  total : ∀ n p, ∃ q k, Ext q p ∧ decides n k q

/-- 存在一个名字，对每个基模型函数，稠密多个条件迫使该名字最终支配它。 -/
def AddsDominating (F : Set Baire) : Prop :=
  ∃ d : RealName F, ∀ (g : Baire) (p : Cond F),
    ∃ (q : Cond F) (N : ℕ), Ext q p ∧
      ∀ n k r, N ≤ n → Ext r q → d.decides n k r → g n ≤ k

/-- 像集最终共尾，且每个输出坐标的上界可由输入的有限个坐标上界保证。 -/
def HasDominatingImage (F : Set Baire) : Prop :=
  ∃ Φ : F → Baire,
    (∀ (f : F) (n : ℕ), ∃ m : ℕ, ∀ h : F,
      (∀ i, i < m → h.val i ≤ f.val i) → Φ h n ≤ Φ f n) ∧
    ∀ g : Baire, ∃ (f : F) (N : ℕ), ∀ n, N ≤ n → g n ≤ Φ f n

/-- Cohen 强迫取 ω 的有限序列，最新的数字放在表头。 -/
def CohenExt (d c : Stem) : Prop := ∃ t : Stem, d = t ++ c

/-- G c p 表示 Cohen 条件 c 见证 p 属于滤子名字。最后一项要求对每个
基模型稠密集 D，见证滤子与 D 相交的 Cohen 条件稠密。 -/
def CohenAddsGeneric (F : Set Baire) : Prop :=
  ∃ G : Stem → Cond F → Prop,
    (∀ c d p, CohenExt d c → G c p → G d p) ∧
    (∀ c p q, G c p → Ext p q → G c q) ∧
    (∀ c p q, G c p → G c q →
      ∃ d r, CohenExt d c ∧ G d r ∧ Ext r p ∧ Ext r q) ∧
    ∀ D : Set (Cond F), (∀ p, ∃ q ∈ D, Ext q p) →
      ∀ c, ∃ d p, CohenExt d c ∧ G d p ∧ p ∈ D

def CountablyCofinal (F : Set Baire) : Prop :=
  ∃ a : ℕ → F, ∀ f : F, ∃ j : ℕ, f.val ≤ (a j).val

theorem main :
    ∀ (F : Set Baire), F.Nonempty → DirectedFamily F →
      (∀ f ∈ F, ∃ g ∈ F, f < g) →
      (∀ f g : Baire, g ∈ F → f ≤ g → f ∈ F) →
      (AddsDominating F ↔ HasDominatingImage F) ∧
      (CohenAddsGeneric F ↔ CountablyCofinal F) := by sorry

end OMA.S_mo_57763_c2
