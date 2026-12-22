import OMAStatements.S_oeis_a272303

/-!
# Explicit `4 × 4` Distinct-Prime Semimagic Squares Discharging `n = 136` and `n = 138` (oeis-a272303)

Constructs explicit `4 × 4` semimagic squares of `16` distinct primes for `n = 136` and `n = 138`,
reparametrizing `Even n ∧ 134 < n` and reducing `oeis-a272303` strictly to `n = 2 * m` with `70 ≤ m` (`140 ≤ n`).
-/

namespace OMA.R_oeis_a272303_R1

open OMA.S_oeis_a272303

/-- Certified `4 × 4` distinct-prime semimagic squares at `n = 136` and `n = 138`. -/
def H1 : Prop :=
  IsMagicSum 136 ∧ IsMagicSum 138

/-- Existence of a `4 × 4` distinct-prime semimagic square for `n = 2 * m` restricted strictly to `70 ≤ m` (`140 ≤ n`). -/
def H2 : Prop :=
  ∀ m : ℕ, 70 ≤ m → IsMagicSum (2 * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272303.main := by
  rintro ⟨h136, h138⟩ h2 n hev hgt
  rcases hev with ⟨m, rfl⟩
  rw [show m + m = 2 * m by ring] at hgt ⊢
  by_cases hle : m ≤ 69
  · have hc : m = 68 ∨ m = 69 := by omega
    rcases hc with rfl | rfl
    · exact h136
    · exact h138
  · exact h2 m (by omega)

end OMA.R_oeis_a272303_R1
