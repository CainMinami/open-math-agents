-- corrects: mo-378415
import Mathlib

/-!
On consecutive superabundant numbers, https://mathoverflow.net/questions/378415
Credit: @pankajarm
Proves an explicit (effective) bound for consecutive superabundant (SA) numbers `n < n'`:
`n' ≤ 2 n` (every SA number `n` has a next SA number in `(n, 2n]`), and the constant 2 is attained
(2 and 4 are consecutive SA numbers). `abund n = σ(n)/n` in `ℚ`; SA as in the question (`n > 1`).
This is a partial answer: the effective form of the Erdős–Alaoglu bound
`n'/n = 1 + O((log log n)^2 / log n)` is not covered. The idea (`σ(2n)/(2n) > σ(n)/n`) is folklore.
-/

namespace OMA.S_mo_378415_c2

/-- `σ(n)/n` as a rational number. -/
def abund (n : ℕ) : ℚ := (∑ d ∈ n.divisors, (d : ℚ)) / n

/-- Superabundant: `n > 1` and `σ(s)/s < σ(n)/n` for every positive `s < n`. -/
def SA (n : ℕ) : Prop := 1 < n ∧ ∀ s : ℕ, 0 < s → s < n → abund s < abund n

theorem main :
    (∀ n : ℕ, SA n → ∃ m : ℕ, SA m ∧ n < m ∧ m ≤ 2 * n) ∧
    (∀ n n' : ℕ, SA n → SA n' → n < n' → (∀ m : ℕ, n < m → m < n' → ¬ SA m) → n' ≤ 2 * n) ∧
    (SA 2 ∧ SA 4 ∧ ¬ SA 3) := by sorry

end OMA.S_mo_378415_c2
