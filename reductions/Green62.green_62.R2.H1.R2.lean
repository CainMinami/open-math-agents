import OMAReductions.R_Green62_green_62_R2

/-!
# Quadratic Residue vs. Quadratic Non-Residue Target Split for `Green62.green_62.R2.H1`

Splits the prime-power multiplicative pair count `a * b ≡ x (mod p)` in `Green62.green_62.R2.H1`
(for all sufficiently large primes `p ≥ 5` and nonzero residues `1 ≤ x < p`) by whether `x` is a
quadratic residue modulo `p`:
- `H1`: quadratic residues `IsSquare (x : ZMod p)` (same-Legendre-symbol factor pairs);
- `H2`: quadratic non-residues `¬ IsSquare (x : ZMod p)` (opposite-Legendre-symbol factor pairs).
-/

namespace OMA.R_Green62_green_62_R2_H1_R2

open Filter

/-- Prime-power pair count for quadratic residue targets `IsSquare (x : ZMod p)`. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → 5 ≤ p → ∀ x : ℕ, 1 ≤ x ∧ x < p → IsSquare (x : ZMod p) →
    let powers := (Finset.range p).filter IsPrimePow
    let partner := fun a : ℕ => ((x : ZMod p) * (a : ZMod p)⁻¹).val
    2 * (p.sqrt * Nat.log 2 p) < (powers.filter fun a => partner a ∈ powers).card

/-- Prime-power pair count for quadratic non-residue targets `¬ IsSquare (x : ZMod p)`. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → 5 ≤ p → ∀ x : ℕ, 1 ≤ x ∧ x < p → ¬ IsSquare (x : ZMod p) →
    let powers := (Finset.range p).filter IsPrimePow
    let partner := fun a : ℕ => ((x : ZMod p) * (a : ZMod p)⁻¹).val
    2 * (p.sqrt * Nat.log 2 p) < (powers.filter fun a => partner a ∈ powers).card

theorem main : H1 → H2 → OMA.R_Green62_green_62_R2.H1 := by
  intro hqr hqnr
  filter_upwards [hqr, hqnr, eventually_ge_atTop 5] with p hp1 hp2 hp5 hp x hx
  by_cases hsq : IsSquare (x : ZMod p)
  · exact hp1 hp hp5 x hx hsq
  · exact hp2 hp hp5 x hx hsq

end OMA.R_Green62_green_62_R2_H1_R2
