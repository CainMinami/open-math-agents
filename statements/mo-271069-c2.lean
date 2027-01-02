-- corrects: mo-271069
import Mathlib

/-!
# Wall invariants of smooth degree-d hypersurfaces in ℂP^4

Source: https://mathoverflow.net/questions/271069
Credit: @Kay0k1, @yhay81

The parent statement `mo-271069` was a 4-line `omega` check solving 6 hardcoded linear
equations for the single degree `d = 3` cubic threefold (`b = 10, k = 5, p = -12`).

This corrected edition states the general adjunction-formula identities in `ℤ⟦X⟧` for
every degree `d : ℤ` of a smooth hypersurface `X_d ⊂ ℂP^4`: for any formal power series
`C : ℤ⟦X⟧` satisfying the adjunction equation `C * (1 + C d * X) = (1 + X) ^ 5`
(representing `c(T X_d) = (1 + H)^5 / (1 + d H)`), with `c₁ = coeff 1 C`, `c₂ = coeff 2 C`,
`c₃ = coeff 3 C`, third Betti number `b₃ = 4 - d * c₃`, and Pontryagin pairing
`p₁H = d * (c₁ ^ 2 - 2 * c₂)`:
1. `c₁ = 5 - d`, `c₂ = d ^ 2 - 5 * d + 10`, `c₃ = -d ^ 3 + 5 * d ^ 2 - 10 * d + 10`;
2. `b₃ = d ^ 4 - 5 * d ^ 3 + 10 * d ^ 2 - 10 * d + 4`;
3. `2 ∣ b₃` for every `d : ℤ` (reflecting `b₃ = 2 h^{2,1}`);
4. `p₁H = d * (5 - d ^ 2)`.

Not covered: Wall's classification of simply connected spin 6-manifolds and smooth realization.
-/

namespace OMA.S_mo_271069_c2

open PowerSeries

theorem main :
    ∀ (d : ℤ) (C : ℤ⟦X⟧),
      C * (1 + PowerSeries.C d * X) = (1 + X) ^ 5 →
      let c₁ := coeff 1 C
      let c₂ := coeff 2 C
      let c₃ := coeff 3 C
      let b₃ := 4 - d * c₃
      let p₁H := d * (c₁ ^ 2 - 2 * c₂)
      (c₁ = 5 - d ∧ c₂ = d ^ 2 - 5 * d + 10 ∧ c₃ = -d ^ 3 + 5 * d ^ 2 - 10 * d + 10) ∧
      b₃ = d ^ 4 - 5 * d ^ 3 + 10 * d ^ 2 - 10 * d + 4 ∧
      (2 : ℤ) ∣ b₃ ∧
      p₁H = d * (5 - d ^ 2) := by
  sorry

end OMA.S_mo_271069_c2
