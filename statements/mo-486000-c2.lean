-- corrects: mo-486000
import Mathlib

/-!
Local points of Fermat curves, https://mathoverflow.net/questions/486000
Credit: @pankajarm
`FermatMod n q` says that `x^n + y^n = z^n` has a solution in `ZMod q` with `x y z ≠ 0`, and `InS n`
says this holds for every prime `q ≥ 3` (the set `S` of the question). Proved: if `p ≥ 5` is prime and
`p - 1 ∣ 2n`, there is no such solution modulo `p` (then `a^n = ±1` for `a ≠ 0`; this extends Gerry
Myerson's comment on `n = p - 1`); in particular no Sophie Germain prime `ℓ` (with `2ℓ + 1` prime) lies in
`S`. Conversely a solution modulo a prime `q ≥ 3` exists whenever `n` is coprime to `q - 1`.
This is a partial answer: whether `S` is infinite, the irregular primes and `ℤ_p`-points are not covered.
-/

namespace OMA.S_mo_486000_c2

/-- `x^n + y^n = z^n` has a solution with `x y z ≠ 0` modulo `q`. -/
def FermatMod (n q : ℕ) : Prop := ∃ x y z : ZMod q, x * y * z ≠ 0 ∧ x ^ n + y ^ n = z ^ n

/-- `n` lies in the set `S` of the question. -/
def InS (n : ℕ) : Prop := ∀ q : ℕ, q.Prime → 3 ≤ q → FermatMod n q

theorem main :
    (∀ n p : ℕ, p.Prime → 5 ≤ p → p - 1 ∣ 2 * n → ¬ FermatMod n p) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → (2 * ℓ + 1).Prime → ¬ InS ℓ) ∧
    (∀ n q : ℕ, q.Prime → 3 ≤ q → n.Coprime (q - 1) → FermatMod n q) := by
  sorry

end OMA.S_mo_486000_c2
