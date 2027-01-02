-- corrects: mse-4191460
import Mathlib

/-!
Does this "improvement" to I(m) < 2, if p^k m^2 is an odd perfect number with special prime p, work?,
https://math.stackexchange.com/questions/4191460
Credit: @pankajarm
The question asks whether, for an odd perfect number `N = p^k m^2` in Euler's form, one may conclude
`I(m^2) > 8/5 ≥ I(m)`, where `I(x) = σ(x)/x` (which would lead to the asker's conjecture `p = 5`).
Partial answer: for every perfect number `N = p^k m^2` with `p` prime, `p ≡ k ≡ 1 (mod 4)` and `gcd(p, m) = 1`
(oddness of `N` is not used), `main` proves `I(p^k) < 5/4`, `8/5 < I(m^2) < 2`, `I(m) ≤ I(m^2)`,
`I(m^2) ≤ I(m)^2`, hence `8/5 < I(m)^2` and `I(m) < 2`; so `I(m)` lies strictly between `√(8/5)` and `2`.
Whether `I(m) ≤ 8/5` holds (the question) and the conjecture `p = 5` stay open and are not covered; the
question's argument via `sup I(m) ≤ inf I(m^2)` is not formalized. These bounds are standard elementary facts.
The parent proved only the first two bounds, the preliminary steps the question already contains.
-/

namespace OMA.S_mse_4191460_c2

open scoped ArithmeticFunction.sigma

/-- The abundancy index `I(n) = σ(n)/n`. -/
def abundancy (n : ℕ) : ℚ := (σ 1 n : ℚ) / n

theorem main :
    ∀ p k m : ℕ, p.Prime → p % 4 = 1 → k % 4 = 1 → p.Coprime m → 0 < m →
      σ 1 (p ^ k * m ^ 2) = 2 * (p ^ k * m ^ 2) →
      abundancy (p ^ k) < 5 / 4 ∧ 8 / 5 < abundancy (m ^ 2) ∧ abundancy (m ^ 2) < 2 ∧
      abundancy m ≤ abundancy (m ^ 2) ∧ abundancy (m ^ 2) ≤ abundancy m ^ 2 ∧
      8 / 5 < abundancy m ^ 2 ∧ abundancy m < 2 := by sorry

end OMA.S_mse_4191460_c2
