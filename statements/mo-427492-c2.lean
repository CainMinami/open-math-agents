-- corrects: mo-427492
import Mathlib

/-!
原题 https://mathoverflow.net/questions/427492

第零层是核。每个正整数层只选择对称的核陪集，且须避开前一球及
所有由两个较小正半径的球相加所强制包含的点。最后要求各球覆盖全群。
这给出无重复的参数化，允许无限层集和非平凡的核。
-/

namespace OMA.S_mo_427492_c2

variable {G : Type} [AddCommGroup G]

def IsLength (l : G → ℕ) : Prop :=
  l 0 = 0 ∧ (∀ x, l (-x) = l x) ∧ ∀ x y, l (x + y) ≤ l x + l y

def Proper (l : G → ℕ) : Prop := ∀ n, {x | l x = n}.Finite

inductive Ball (A : ℕ → Set G) : ℕ → G → Prop where
  | layer {n x} : x ∈ A n → Ball A n x
  | grow {n x} : Ball A n x → Ball A (n + 1) x
  | join {i j x y} : 0 < i → 0 < j → Ball A i x → Ball A j y →
      Ball A (i + j) (x + y)

def Forced (B : ℕ → G → Prop) (n : ℕ) (x : G) : Prop :=
  B n x ∨ ∃ i j, 0 < i ∧ 0 < j ∧ i + j = n + 1 ∧
    ∃ y z, B i y ∧ B j z ∧ y + z = x

def Admissible (A : ℕ → Set G) : Prop :=
  0 ∈ A 0 ∧
  (∀ n x, x ∈ A n → -x ∈ A n) ∧
  (∀ n x k, x ∈ A n → k ∈ A 0 → x + k ∈ A n) ∧
  (∀ n x, x ∈ A (n + 1) → ¬ Forced (Ball A) n x) ∧
  ∀ x, ∃ n, Ball A n x

def Represents (A : ℕ → Set G) (l : G → ℕ) : Prop :=
  ∀ n x, Ball A n x ↔ l x ≤ n

def Classification (H : Type) [AddCommGroup H] : Prop :=
  (∀ l : H → ℕ, IsLength l → ∃! A, Admissible A ∧ Represents A l) ∧
  (∀ A : ℕ → Set H, Admissible A → ∃! l, IsLength l ∧ Represents A l) ∧
  (∀ (A : ℕ → Set H) (l : H → ℕ), Admissible A → Represents A l →
    (Proper l ↔ A 0 = {0} ∧ ∀ n, (A (n + 1)).Finite))

theorem main : Classification ℤ ∧ ∀ d : ℕ, Classification (Fin d → ℤ) := by sorry

end OMA.S_mo_427492_c2
