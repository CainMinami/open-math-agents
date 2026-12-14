import OMAReductions.R_Erdos102_erdos_102_R2

/-!
# Exact `M = 0` Discharge, Dyadic Monotonicity (`M = 2^r`), and `M = 1` vs. `2^r` Split for `Erdos102.erdos_102.R2.H2`

Unconditionally proves:
1. `M = 0`: `(0 : ℕ∞) ≤ Erdos102.h (1 / (k + 1)) n` holds identically for all `k` and `n`.
2. Monotonicity in `M`: `M ≤ 2 ^ M` transfers `(2 ^ M : ℕ∞) ≤ h(...)` directly to `(M : ℕ∞) ≤ h(...)`.

Splits the sole remaining open leaf `OMA.R_Erdos102_erdos_102_R2.H2` cleanly into:
- `H1`: unit lower bound `M = 1` (`1 ≤ Erdos102.h (1 / (k + 1)) n`);
- `H2`: dyadic lower bounds `M = 2 ^ r` (`1 ≤ r`).
-/

namespace OMA.R_Erdos102_erdos_102_R2_H2_R3

open Filter

/-- Eventual unit lower bound `1 ≤ Erdos102.h (1 / (k + 1)) n` (`M = 1`). -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, (1 : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n

/-- Eventual dyadic lower bounds `(2 ^ r : ℕ∞) ≤ Erdos102.h (1 / (k + 1)) n` (`1 ≤ r`). -/
def H2 : Prop :=
  ∀ k r : ℕ, 1 ≤ r → ∀ᶠ n in atTop, ((2 ^ r : ℕ) : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_R2.H2 := by
  intro h1 hdyad k M
  by_cases hM0 : M = 0
  · subst hM0
    exact Eventually.of_forall fun _ => by simp
  · by_cases hM1 : M = 1
    · subst hM1
      simpa using h1 k
    · have hle : (M : ℕ∞) ≤ ((2 ^ M : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      filter_upwards [hdyad k M (by omega)] with n hn
      exact le_trans hle hn

end OMA.R_Erdos102_erdos_102_R2_H2_R3
