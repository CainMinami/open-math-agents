-- corrects: mo-180380
import Mathlib

namespace OMA.S_mo_180380_c2

open scoped Matrix Matrix.Norms.Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def score {n : ℕ} (O X : Mat n) : ℝ := (Xᴴ * O).trace.re

def admissible {n : ℕ} (T : ℝ) (B : ℝ → Mat n) : Prop :=
  Continuous B ∧ B 0 = 0 ∧ B T = 0

/-- First variation by variation of constants for unrestricted complex matrix
controls. U and V solve the forward and backward equations from the identity.
W supplies the perturbed solutions, assumed jointly continuous in parameter
and time. Stationarity in every admissible direction is possible exactly
for the constant zero objective. -/
theorem main : ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ (O : Mat n)
    (A U V : ℝ → Mat n) (W : (ℝ → Mat n) → ℝ → ℝ → Mat n),
    Continuous A → U 0 = 1 → V 0 = 1 →
    (∀ t, HasDerivAt U (A t * U t) t) →
    (∀ t, HasDerivAt V (-(V t * A t)) t) →
    (∀ B, admissible T B → Continuous (Function.uncurry (W B)) ∧
      W B 0 = U ∧ ∀ ε : ℝ, W B ε 0 = 1 ∧
        ∀ t, HasDerivAt (W B ε) ((A t + ε • B t) * W B ε t) t) →
    (∀ B, admissible T B →
      HasDerivAt (fun ε => score O (W B ε T))
        (score O (U T * ∫ t in (0 : ℝ)..T, V t * B t * U t)) 0) ∧
    ((∀ B, admissible T B →
      HasDerivAt (fun ε => score O (W B ε T)) 0 0) ↔ O = 0) := by sorry

end OMA.S_mo_180380_c2
