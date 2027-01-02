import OMAStatements.S_mo_402357_c2

-- Reduction mo-402357-c2.R1 of Recovering basic information about perfect numbers from a Dirichlet series
-- Credit: @adavidzh

namespace OMA.R_mo_402357_c2_R1
open OMA.S_mo_402357_c2
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (s : ℂ), Nonempty (ℂ) → 2 < s.re →
      (∀ n : ℕ, 0 < n →
        (Tendsto (verticalMean s n) atTop (𝓝 0) ↔ Nat.Perfect n)) ∧
      (∀ p k : ℕ, p.Prime →
        (∃ L : ℂ, Tendsto (verticalMean s (p ^ k)) atTop (𝓝 L) ∧ L.re ≤ -1) ∧
        ¬ Nat.Perfect (p ^ k)) ∧
      (∀ q n : ℕ, (q = 3 ∨ q = 4) → n ≡ q - 1 [MOD q] →
        (∃ a : ℕ, Tendsto (verticalMean s n) atTop (𝓝 ((q : ℂ) * a - 2 * n)) ∧
          (q : ℂ) * a - 2 * n ≠ 0) ∧ ¬ Nat.Perfect n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : ℂ), ¬ Nonempty (ℂ) → 2 < s.re →
      (∀ n : ℕ, 0 < n →
        (Tendsto (verticalMean s n) atTop (𝓝 0) ↔ Nat.Perfect n)) ∧
      (∀ p k : ℕ, p.Prime →
        (∃ L : ℂ, Tendsto (verticalMean s (p ^ k)) atTop (𝓝 L) ∧ L.re ≤ -1) ∧
        ¬ Nat.Perfect (p ^ k)) ∧
      (∀ q n : ℕ, (q = 3 ∨ q = 4) → n ≡ q - 1 [MOD q] →
        (∃ a : ℕ, Tendsto (verticalMean s n) atTop (𝓝 ((q : ℂ) * a - 2 * n)) ∧
          (q : ℂ) * a - 2 * n ≠ 0) ∧ ¬ Nat.Perfect n)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_402357_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : Nonempty (ℂ)
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_mo_402357_c2_R1
