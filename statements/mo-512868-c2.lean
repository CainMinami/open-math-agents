-- corrects: mo-512868
import Mathlib

/-!
# Ordinary and intersection Betti numbers of singular Grassmannian Schubert varieties X_{(a, 1)}

Source: https://mathoverflow.net/questions/512868
Credit: @Kay0k1, @yhay81

Correction over `mo-512868`: the parent statement only worked out the single diagram `(2, 1)`
in `Gr(2, 4)`. This corrected edition states the general result for the entire infinite
family of singular two-row hook Schubert varieties `X_{(a, 1)} ⊂ Gr(2, a + 2)` for every
`a ≥ 2` (recovering `(2, 1)` at `a = 2`):
1. the ordinary Betti numbers `bettiHook a d`, counting subdiagrams `(i, j)` of `(a, 1)`
   (`0 ≤ j ≤ 1`, `j ≤ i ≤ a`) of size `i + j = d`, equal `1` for `d = 0, 1, a + 1`, `2`
   for `2 ≤ d ≤ a`, and `0` for `d > a + 1`;
2. ordinary Poincaré duality fails for every `a ≥ 2` (`bettiHook a 1 = 1 ≠ 2 = bettiHook a a`);
3. adding a degree-1 Kazhdan-Lusztig correction `c` at the singular point cell `(0, 0)`
   restores Poincaré duality `ih d = ih (a + 1 - d)` for all `d ≤ a + 1` if and only if
   `c = 1`, yielding the exact intersection Betti numbers `1, 2, ..., 2, 1` (`2` in degrees
   `1 ≤ d ≤ a`, `1` in degrees `0` and `a + 1`).

Not covered: general Lascoux-Schützenberger tree algorithm for Kazhdan-Lusztig polynomials
of arbitrary Young diagrams in `Gr(k, n)`.
-/

namespace OMA.S_mo_512868_c2

/-- The ordinary Betti number in complex degree `d` of the Schubert variety `X_{(a, 1)}`,
counting subdiagrams `(i, j)` with `j ≤ 1`, `j ≤ i ≤ a`, and `i + j = d`. -/
def bettiHook (a d : ℕ) : ℕ :=
  ((Finset.range (a + 1) ×ˢ Finset.range 2).filter fun p => p.2 ≤ p.1 ∧ p.1 + p.2 = d).card

theorem main :
    ∀ a : ℕ, 2 ≤ a →
      (bettiHook a 0 = 1 ∧ bettiHook a 1 = 1 ∧ bettiHook a (a + 1) = 1 ∧
        (∀ d : ℕ, 2 ≤ d → d ≤ a → bettiHook a d = 2) ∧
        (∀ d : ℕ, a + 1 < d → bettiHook a d = 0)) ∧
      bettiHook a 1 ≠ bettiHook a a ∧
      (∀ c : ℕ,
        let ih := fun d => bettiHook a d + if d = 1 then c else 0
        (∀ d : ℕ, d ≤ a + 1 → ih d = ih (a + 1 - d)) ↔ c = 1) := by
  sorry

end OMA.S_mo_512868_c2
