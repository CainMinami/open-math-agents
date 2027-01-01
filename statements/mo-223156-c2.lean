-- corrects: mo-223156
import Mathlib

/-!
# 三个带独立符号的幂之和

原题 https://mathoverflow.net/questions/223156 在列出同余条件后，逐项提出逆命题，
并讨论能否用有限组同余条件刻画可表示性。这里回答其中的偶数指数问题。

保留原帖对四次幂和六次幂列出的全部筛选条件，仅用于检验逆命题的前提。
其中有些条件并非必要条件，例如 -3 可以表示。27 同时反驳这两个逆命题。
更一般地，对任意正模数，在可表示的 3 所在的剩余类中，存在任意大的正整数，
通过这两组检验，却对所有大于 3 的偶数指数同时不可表示。取模数为任意有限组
模数的乘积即可排除任何这样的同余刻画。这里不对奇数指数的逆命题作断言。
-/

namespace OMA.S_mo_223156_c2

def S (k : ℕ) : Set ℤ :=
  {n | ∃ x y z a b c : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
    (c = 1 ∨ c = -1) ∧ n = a * x ^ k + b * y ^ k + c * z ^ k}

def Passes4 (n : ℤ) : Prop := n % 8 ∉ ([4, 5, 6] : List ℤ)

def Passes6 (n : ℤ) : Prop :=
  n % 7 ∉ ([4, 5] : List ℤ) ∧ n % 8 ∉ ([4, 5, 6] : List ℤ) ∧
  n % 9 ∉ ([4, 5, 6, 7] : List ℤ) ∧ n % 13 ∉ ([4, 5, 6, 7, 8, 9] : List ℤ)

theorem main :
    (Passes4 27 ∧ Passes6 27 ∧ ∀ k : ℕ, 3 < k → Even k → (27 : ℤ) ∉ S k) ∧
    (∀ M : ℕ, 0 < M → ∀ B : ℕ, ∃ n : ℤ, (B : ℤ) < n ∧ n ≡ 3 [ZMOD (M : ℤ)] ∧
      Passes4 n ∧ Passes6 n ∧
      ∀ k : ℕ, 3 < k → Even k → (3 : ℤ) ∈ S k ∧ n ∉ S k) := by sorry

end OMA.S_mo_223156_c2
