-- corrects: mo-440972
import Mathlib

/-!
# Which numbers are the sum of two palindromes?
https://mathoverflow.net/questions/440972

对任意输入给出递归判定算法。每次在两端添加相同数字，
内部允许零，最外层用十进制规范表示排除多余的前导零。
零的数字表为空，也算回文。
-/

namespace OMA.S_mo_440972_c2

def IsPal (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

def centers : List (List ℕ) :=
  [] :: (List.range 10).map (fun d => [d])

/-- 长度至多为 k 的十进制回文串。 -/
def mirrors : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => centers
  | k + 2 =>
    let inner := mirrors k
    centers ++ (List.range 10).flatMap fun d =>
      inner.map fun l => d :: (l ++ [d])

def twoPal (n : ℕ) : Bool :=
  (mirrors (Nat.digits 10 n).length).any fun l =>
    let a := Nat.ofDigits 10 l
    let r := Nat.digits 10 (n - a)
    decide (a ≤ n ∧ Nat.digits 10 a = l ∧ r.reverse = r)

theorem main : ∀ n : ℕ, twoPal n = true ↔
    ∃ a b : ℕ, IsPal a ∧ IsPal b ∧ a + b = n := by sorry

end OMA.S_mo_440972_c2
