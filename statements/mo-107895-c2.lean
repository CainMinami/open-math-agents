-- corrects: mo-107895
import Mathlib

namespace OMA.S_mo_107895_c2

/-!
对固定的正整数 n，从 n 到 1 逐个确定每种部件的重数。
已选的大部件各贡献一个二项式系数，决定当前重数所在的剩余类。
最后保留总和为 n 的分拆，取其任意排列即得全部解。
-/

def generate (n : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, parts => if parts.sum = n then [parts] else []
  | j + 1, parts =>
    let d := n / Nat.gcd n (j + 1).factorial
    let b := (parts.map fun x => x.choose (j + 1)).sum
    ((List.range (n / (j + 1) + 1)).filter fun c => d ∣ c + b).flatMap fun c =>
      generate n j (List.replicate c (j + 1) ++ parts)

theorem main : ∀ (n : ℕ), 0 < n → ∀ xs : List ℕ,
    ((∀ x ∈ xs, 0 < x) ∧ xs.sum = n ∧
      ∀ k : ℕ, 0 < k → n ∣ (xs.map fun x => x ^ k).sum) ↔
    ∃ ys ∈ generate n n [], xs.Perm ys := by sorry

end OMA.S_mo_107895_c2
