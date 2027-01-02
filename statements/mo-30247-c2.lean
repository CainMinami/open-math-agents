-- corrects: mo-30247
import Mathlib

/-!
Elliptic curves with CM and Hecke L-series, https://mathoverflow.net/questions/30247
Credit: @pankajarm
Background result: the local form of the fact the question starts from, for the curves `E : y² = x³ + D`, which have complex
multiplication by `ℤ[ω]`, `ω² + ω + 1 = 0`. Let `p ∤ 6D` be prime and let `P_p(T) = 1 - a_p T + p T²` be the Euler factor of
the Hasse-Weil L-series, `a_p = p - #{affine points mod p}`. If `p ≡ 1 mod 3` (split in `ℤ[ω]`), then
`P_p(T) = (1 - πT)(1 - π'T)` with `π = a + bω`, `π' = a + bω²` and `ππ' = p`. If `p ≡ 2 mod 3` (inert), then
`P_p(T) = 1 - (-p) T²`. So each factor is a product over the primes of `ℤ[ω]` above `p`, as in a Hecke L-series
(classical: Gauss, Deuring; the proof uses Jacobi sums).
Not covered: that these `π` are the values of one Hecke character, the primes dividing `6D`, and curves without CM.
-/

namespace OMA.S_mo_30247_c2

/-- The number of affine points of `y² = x³ + D` over `ℤ/p`. -/
noncomputable def affineCount (p : ℕ) (D : ℤ) : ℕ :=
  Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + (D : ZMod p)}

/-- The Euler factor `1 - a_p T + p T²`, where `a_p = p + 1 - #E(𝔽_p)` and `#E(𝔽_p)` counts the point at infinity. -/
noncomputable def eulerFactor (p : ℕ) (D : ℤ) (T : ℂ) : ℂ :=
  1 - ((p : ℂ) + 1 - ((affineCount p D : ℂ) + 1)) * T + p * T ^ 2

theorem main : ∀ (D : ℤ) (p : ℕ) (ω : ℂ), p.Prime → ¬ (p : ℤ) ∣ 6 * D → ω ^ 2 + ω + 1 = 0 →
    (p % 3 = 1 → ∃ a b : ℤ, ((a : ℂ) + b * ω) * (a + b * ω ^ 2) = p ∧
      ∀ T : ℂ, eulerFactor p D T = (1 - (a + b * ω) * T) * (1 - (a + b * ω ^ 2) * T)) ∧
    (p % 3 = 2 → ∀ T : ℂ, eulerFactor p D T = 1 - (-(p : ℂ)) * T ^ 2) := by sorry

end OMA.S_mo_30247_c2
