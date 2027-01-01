-- corrects: mo-13472
import Mathlib

/-!
MathOverflow 13472 的一般等差数列问题。对每个可逆的剩余类，
用 orderOf 表示最小正周期，要求其所有素因子均不超过 n。
原帖另列的二次数域特殊问题不在此命题中单独断言。
-/

open NumberField

namespace OMA.S_mo_13472_c2

theorem main : ∀ (K : Type) [Field K] [NumberField K] (x : 𝓞 K), x ≠ 0 →
    (∀ m : ℕ, 0 < m → x ^ m ≠ 1) →
    ∀ n : ℕ, 2 ≤ n → ∀ a d : ℕ, 0 < d → Nat.Coprime a d →
      {p : ℕ | p.Prime ∧ (∃ k : ℕ, p = a + k * d) ∧
        let y := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) x
        IsUnit y ∧ ∀ q : ℕ, q.Prime → q ∣ orderOf y → q ≤ n}.Infinite := by
  sorry

end OMA.S_mo_13472_c2
