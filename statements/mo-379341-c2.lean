-- corrects: mo-379341
import Mathlib

/-! # A path between two maximal ideals
https://mathoverflow.net/questions/379341

A countable diagram of saturated multiplicative sets. The last refinement
condition tests sums on all sufficiently short rational subintervals.
Only one-sided exclusions are required at the two marked indices.
-/
namespace OMA.S_mo_379341_c2

def Certificate {R : Type} [CommRing R] (p q : Ideal R) : Prop :=
  ∃ S : ℚ → ℚ → Submonoid R,
    (∀ l u : ℚ, l < u → (0 : R) ∉ S l u) ∧
    (∀ l u : ℚ, ∀ a b : R, a * b ∈ S l u → a ∈ S l u ∧ b ∈ S l u) ∧
    (∀ l u i j : ℚ, l ≤ i → j ≤ u → S l u ≤ S i j) ∧
    (∀ l u : ℚ, l < u → ∀ a b : R, a + b ∈ S l u →
      ∃ d : ℚ, 0 < d ∧ ∀ i j : ℚ, l ≤ i → i < j → j ≤ u → j - i < d →
        a ∈ S i j ∨ b ∈ S i j) ∧
    (∀ l u : ℚ, l < 0 → 0 < u → ∀ a ∈ p, a ∉ S l u) ∧
    (∀ l u : ℚ, l < 1 → 1 < u → ∀ a ∈ q, a ∉ S l u)

theorem main : ∀ (R : Type) [CommRing R] (p q : PrimeSpectrum R),
    p.asIdeal.IsMaximal → q.asIdeal.IsMaximal →
    (Nonempty (Path p q) ↔ Certificate p.asIdeal q.asIdeal) := by sorry
end OMA.S_mo_379341_c2
