-- corrects: mo-381266
import Mathlib

/-!
MathOverflow 381266, https://mathoverflow.net/q/381266

For fixed uniform laws on {-a,a} and {-b,b}, compute the gap for every
sample from their supports, at any common strong convexity modulus c ≥ 1.
The absolute term is twice ab times the difference in positive frequencies
in absolute value. Even perfectly representative samples leave a gap of
at least (a-b)²/2. The population constraint holds on the entire real line.
-/

namespace OMA.S_mo_381266_c2

def population (c a b : ℝ) : Set ℝ := {z | ∃ f g : ℝ → ℝ,
  StrongConvexOn Set.univ c f ∧ StrongConvexOn Set.univ c g ∧
  (∀ x y, x * y ≤ f x + g y) ∧ z = (f a + f (-a) + g b + g (-b)) / 2}

def empirical {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : Set ℝ :=
  {z | ∃ f g df dg : Fin n → ℝ,
    (∀ i j, x i * y j ≤ f i + g j) ∧
    (∀ i j, f j + df j * (x i - x j) + c / 2 * (x j - x i)^2 ≤ f i) ∧
    (∀ i j, g j + dg j * (y i - y j) + c / 2 * (y j - y i)^2 ≤ g i) ∧
    z = ((∑ i, f i) + ∑ i, g i) / n}

theorem main : ∀ (c a b : ℝ), 1 ≤ c → 0 < a → 0 < b →
    ∀ (n : ℕ), 0 < n → ∀ u v : Fin n → ℝ,
    (∀ i, u i = 1 ∨ u i = -1) → (∀ i, v i = 1 ∨ v i = -1) →
    ∃ s t : ℝ, IsLeast (population c a b) s ∧
      IsLeast (empirical c (fun i => a * u i) (fun i => b * v i)) t ∧
      s - t = (a - b)^2 / 2 + (c - 1) * (a^2 + b^2) / 2 +
        a * b * |(∑ i, u i) - ∑ i, v i| / n ∧
      (a - b)^2 / 2 ≤ s - t := by sorry

end OMA.S_mo_381266_c2
