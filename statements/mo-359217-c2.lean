-- corrects: mo-359217
import Mathlib

/-!
# Counting `n` with `n^2 + 1` coprime to a primorial: exact modular count and failure of the cutoff formula

Source: https://mathoverflow.net/questions/359217
Credit: @yhay81

The parent statement `mo-359217` only stated the asker's flawed equality `N q = formula q`
(which was refuted in 2 lines at `q = 3`) without proving what `formula q` actually counts
or why it strictly exceeds `N q`.

This corrected edition states both parts of the mathematical answer to MO 359217:
1. Exact CRT count: for every `q : ℕ`, `formula q` equals the number of residues
   `n ∈ Finset.range (primorial q)` with `Nat.Coprime (n ^ 2 + 1) (primorial q)`
   (without the cutoff `n ^ 2 + 1 ≤ primorial q`).
2. Strict overcount for `N q`: for every `q ≥ 3`, `N q < formula q` (because `formula q ≥ 3`,
   so some nonzero residue `n` has `n^2 + 1` coprime to `P = primorial q`, and then
   `max n (P - n) ≥ P / 2` satisfies `(max n (P - n))^2 + 1 > P`).

Not covered: asymptotic estimates for `N q` itself as `q → ∞`.
-/

namespace OMA.S_mo_359217_c2

/-- `N(q) = #{n | gcd(n^2 + 1, P) = 1, n^2 + 1 ≤ P}` with `P = primorial q`. -/
def N (q : ℕ) : ℕ :=
  ((Finset.range (primorial q + 1)).filter
    (fun n => Nat.Coprime (n ^ 2 + 1) (primorial q) ∧ n ^ 2 + 1 ≤ primorial q)).card

/-- The residue count modulo `P = primorial q` without the `n^2 + 1 ≤ P` cutoff. -/
def countMod (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun n => Nat.Coprime (n ^ 2 + 1) m)).card

/-- The asker's formula `(∏_{p ≡ 3 (4)} p) · ∏_{p ≡ 1 (4)} (p - 2)` over primes `p ≤ q`. -/
def formula (q : ℕ) : ℕ :=
  (∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 3), p) *
    ∏ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), (p - 2)

theorem main :
    (∀ q : ℕ, countMod (primorial q) = formula q) ∧
    (∀ q : ℕ, 3 ≤ q → N q < formula q) := by
  sorry

end OMA.S_mo_359217_c2
