-- corrects: mo-211276
import Mathlib

/-!
MathOverflow 211276 第 2 问，https://mathoverflow.net/questions/211276
排除生成失败的两个小参数 1 和 2，询问从 3 起的所有情形。
用从零开始的下标表示区间 [-l,l]，逐项相加在整数中进行。
有限群中每个元素的逆都是它的正整数次幂，因此可用子群闭包表述生成性。
-/

namespace OMA.S_mo_211276_c2

def label (l : ℕ) (i : Fin (2 * l + 1)) : ℤ :=
  (i.val : ℤ) - (l : ℤ)

def IsAdditive (l : ℕ) (p : Equiv.Perm (Fin (2 * l + 1))) : Prop :=
  ∃ q : Equiv.Perm (Fin (2 * l + 1)), ∀ i, label l i + label l (p i) = label l (q i)

theorem main :
    ∀ l : ℕ, 3 ≤ l →
      Subgroup.closure {p : Equiv.Perm (Fin (2 * l + 1)) | IsAdditive l p} = ⊤ := by
  sorry

end OMA.S_mo_211276_c2
