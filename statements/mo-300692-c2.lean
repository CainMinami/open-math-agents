-- corrects: mo-300692
import Mathlib

/-!
Zagier's algebraicity of singular moduli, https://mathoverflow.net/questions/300692
Credit: @pankajarm
Background result: the set `M*_m` the question uses to define `Φ_m` is a system of representatives. For
`m ≥ 1`, every integer `2×2` matrix of determinant `m` is `γ M` with `γ ∈ SL₂(ℤ)` acting on the left for
exactly one `R = (a b; 0 d)` with `a d = m`, `a > 0` and `0 ≤ b < d`, and there are `σ(m) = ∑_{d ∣ m} d`
such `R` (the degree of `Φ_m(X, Y)` in `X`). The existence step uses Mathlib's `FixedDetMatrices.reduce`.
The factorization (1) of `Φ_m(X,X)` with multiplicities, and the gcd construction of `H_D`, are not covered.
-/

namespace OMA.S_mo_300692_c2
open Matrix

/-- `R = (a b; 0 d)` with `a d = m`, `a > 0`, `0 ≤ b < d`: an element of `M*_m`. -/
def Rep (m : ℤ) (R : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  R 1 0 = 0 ∧ 0 < R 0 0 ∧ R 0 0 * R 1 1 = m ∧ 0 ≤ R 0 1 ∧ R 0 1 < R 1 1

theorem main : ∀ m : ℕ, 0 < m →
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = m →
      ∃! R, Rep m R ∧ ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) * M = R) ∧
    Set.ncard {R | Rep m R} = ∑ d ∈ m.divisors, d := by
  sorry

end OMA.S_mo_300692_c2
