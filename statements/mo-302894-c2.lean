-- corrects: mo-302894
import Mathlib

/-!
# Gauge invariance of monodromy for general k-periodic n × n difference systems

Source: https://mathoverflow.net/questions/302894
Credit: @Kay0k1, @yhay81

The parent statement `mo-302894` only stated the 2-periodic `2 × 2` trace identity
`((U * B * Q) * (P * A * V)).trace = (B * A).trace`, proved in 3 lines.

This corrected edition states the general gauge-invariance theorem for arbitrary period
`k : ℕ`, arbitrary matrix size `n : ℕ`, and any commutative ring `R`: given a matrix
sequence `A : ℕ → Matrix (Fin n) (Fin n) R` and a `k`-periodic invertible gauge
transformation `G, Ginv : ℕ → Matrix (Fin n) (Fin n) R` (`G k = G 0`, `G i * Ginv i = 1`,
`Ginv i * G i = 1`), the gauge-transformed system `A' i = G (i + 1) * A i * Ginv i`
satisfies:
1. monodromy conjugation: `monodromy A' k = G 0 * monodromy A k * Ginv 0`;
2. trace invariance: `(monodromy A' k).trace = (monodromy A k).trace`;
3. determinant invariance: `(monodromy A' k).det = (monodromy A k).det`;
4. characteristic polynomial invariance: `(monodromy A' k).charpoly = (monodromy A k).charpoly`.

Not covered: the moduli space correspondence and integrable hierarchy structure.
-/

namespace OMA.S_mo_302894_c2

/-- The `m`-step monodromy matrix `A (m - 1) * ⋯ * A 1 * A 0`. -/
def monodromy {R : Type*} [CommRing R] {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | m + 1 => A m * monodromy A m

theorem main :
    ∀ (R : Type*) [CommRing R] (n k : ℕ)
      (A G Ginv : ℕ → Matrix (Fin n) (Fin n) R),
      G k = G 0 →
      (∀ i, G i * Ginv i = 1) →
      (∀ i, Ginv i * G i = 1) →
      let A' : ℕ → Matrix (Fin n) (Fin n) R := fun i => G (i + 1) * A i * Ginv i
      monodromy A' k = G 0 * monodromy A k * Ginv 0 ∧
      (monodromy A' k).trace = (monodromy A k).trace ∧
      (monodromy A' k).det = (monodromy A k).det ∧
      (monodromy A' k).charpoly = (monodromy A k).charpoly := by
  sorry

end OMA.S_mo_302894_c2
