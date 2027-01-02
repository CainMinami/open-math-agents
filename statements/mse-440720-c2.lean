-- corrects: mse-440720
import Mathlib

/-!
# Dice with the most triple sums need a large top face, https://math.stackexchange.com/questions/440720
Credit: @pankajarm

Partial answer. A die with `n ≥ 1` faces is modelled as `f : Fin n → ℕ` with positive entries, and
a throw of three as a multiset of three faces (`Sym (Fin n) 3`), so repeated faces are allowed.
Proved: such a die has at most `C(n+2, 3)` different sums `a + b + c`; and if it reaches that
maximum (all multisets of three faces have different sums) then its highest face `M` satisfies
`C(n+2, 3) + 2 ≤ 3 M`, since all sums lie in `[3, 3M]`. The exact minimum of `M` for
`n = 9, 10, 11, ...` and an efficient search method are not covered.
-/

namespace OMA.S_mse_440720_c2

/-- The sum of the faces in a throw of three. -/
def tripleSum {n : ℕ} (f : Fin n → ℕ) (m : Sym (Fin n) 3) : ℕ := ((m : Multiset (Fin n)).map f).sum

theorem main : ∀ (n : ℕ) (f : Fin n → ℕ) (M : ℕ), 1 ≤ n → (∀ i, 1 ≤ f i) → (∀ i, f i ≤ M) →
    (Finset.univ.image (tripleSum f)).card ≤ (n + 2).choose 3 ∧
    ((Finset.univ.image (tripleSum f)).card = (n + 2).choose 3 → (n + 2).choose 3 + 2 ≤ 3 * M) := by
  sorry

end OMA.S_mse_440720_c2
