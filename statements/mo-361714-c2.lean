-- corrects: mo-361714
import Mathlib

/-!
Recent developments in the proof of Fermat's last theorem, https://mathoverflow.net/questions/361714
Credit: @pankajarm

Background result: the elementary first step that Wiles' proof and the later route through Serre's conjecture (see the
comments of naf and GH from MO) have in common, due to Frey and Serre. Proved:
(1) Fermat's Last Theorem is false if and only if there is a `FreyTriple`: a prime `p ≥ 5` and nonzero coprime integers
`a`, `b`, with `a = 3` mod 4 and `b` even, and `c ≠ 0` with `a ^ p + b ^ p = c ^ p`;
(2) for each such triple the integral Weierstrass curve `freyCurve p a b` is a model over `ℚ` of
`Y ^ 2 = X (X - a ^ p) (X + b ^ p)`, by `X = 4 x`, `Y = 8 y + 4 x`; its discriminant is nonzero and equal to
`(a b c) ^ (2 p) / 2 ^ 8`, and no prime divides both the discriminant and `c₄`, so the reduction at every bad prime is
multiplicative (the curve is semistable).
The question, whether the proof has been simplified, is not settled by this, and nothing about modularity or Galois
representations is formalized. The exponents 3 and 4 used in (1) are in Mathlib.
-/

namespace OMA.S_mo_361714_c2

/-- A normalized counterexample to Fermat's Last Theorem. -/
def FreyTriple (p : ℕ) (a b c : ℤ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧ a % 4 = 3 ∧ b % 2 = 0 ∧ a ^ p + b ^ p = c ^ p

/-- The curve `y² + x y = x³ + ((b^p - 1 - a^p) / 4) x² - (a^p b^p / 16) x`. -/
def freyCurve (p : ℕ) (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 1, a₂ := (b ^ p - 1 - a ^ p) / 4, a₃ := 0, a₄ := -(a ^ p * b ^ p / 16), a₆ := 0 }

theorem main :
    (¬ FermatLastTheorem ↔ ∃ (p : ℕ) (a b c : ℤ), FreyTriple p a b c) ∧
    ∀ (p : ℕ) (a b c : ℤ), FreyTriple p a b c →
      (∀ x y : ℚ, ((freyCurve p a b).map (Int.castRingHom ℚ)).toAffine.Equation x y ↔
        (8 * y + 4 * x) ^ 2 = 4 * x * (4 * x - (a : ℚ) ^ p) * (4 * x + (b : ℚ) ^ p)) ∧
      (freyCurve p a b).Δ ≠ 0 ∧ 2 ^ 8 * (freyCurve p a b).Δ = (a * b * c) ^ (2 * p) ∧
      ∀ q : ℤ, Prime q → q ∣ (freyCurve p a b).Δ → ¬ q ∣ (freyCurve p a b).c₄ := by sorry

end OMA.S_mo_361714_c2
