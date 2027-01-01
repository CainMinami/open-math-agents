-- corrects: mo-116947
import Mathlib

/-!
# 有界至多可数实数集的质心
https://mathoverflow.net/questions/116947
回答 A 和 C，给出满足全部四条公理的显式构造。实直线上的闭凸包
是上下确界之间的闭区间。原题没有要求有限集取算术平均。
-/

namespace OMA.S_mo_116947_c2
open Set

def Domain (E : Set ℝ) : Prop :=
  E.Nonempty ∧ BddBelow E ∧ BddAbove E ∧ E.Countable

def IsCenter (C : Set ℝ → ℝ) : Prop :=
  (∀ E, Domain E → C E ∈ Icc (sInf E) (sSup E)) ∧
  (∀ A B, Domain A → Domain B → Disjoint A B →
    C (A ∪ B) ∈ uIcc (C A) (C B)) ∧
  (∀ E, Domain E → ∀ a b : ℝ, C ((fun x => a*x+b) '' E) = a*C E+b) ∧
  (∀ A B, Domain A → Domain B →
    A.Pairwise (fun x y => Disjoint ((fun z => x+z) '' B) ((fun z => y+z) '' B)) →
    C (image2 (· + ·) A B) = C A + C B)

theorem main :
    ∃ C : Set ℝ → ℝ, IsCenter C ∧
      ∀ E, Domain E → C E = (sInf E + sSup E) / 2 := by sorry

end OMA.S_mo_116947_c2
