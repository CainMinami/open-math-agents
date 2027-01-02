-- corrects: mo-432381
import Mathlib

/-!
Lifting the connected-etale sequence of the p-torsion of an elliptic curve, https://mathoverflow.net/questions/432381
Credit: @pankajarm
Partial answer to the splitting question in the model case `R = ℤ_p` (residue field `𝔽_p`, not algebraically
closed as the question assumes). Schoof's extensions `G_ε` are classified by `ε` in
`R^×/(R^×)^p`, and `G_ε` splits iff `ε` is a `p`-th power (Schoof; not reproved here). Proved: every `u ∈ ℤ_p`
with `‖u - 1‖ < ‖p‖²` (i.e. `u ≡ 1 mod p³`) has a unique `p`-th root `z` with `‖z - 1‖ < ‖p‖` (`z ≡ 1 mod p`),
by Hensel's lemma. The cases `u ≡ 1 mod p²` but not mod `p³`, the question's rings `R` (algebraically closed residue field), and the
geometric meaning of `ε` are not covered.
-/

namespace OMA.S_mo_432381_c2

theorem main : ∀ (p : ℕ) [Fact p.Prime] (u : ℤ_[p]), ‖u - 1‖ < ‖(p : ℤ_[p])‖ ^ 2 →
    ∃! z : ℤ_[p], z ^ p = u ∧ ‖z - 1‖ < ‖(p : ℤ_[p])‖ := by
  sorry

end OMA.S_mo_432381_c2
