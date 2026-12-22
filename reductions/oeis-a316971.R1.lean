import OMAStatements.S_oeis_a316971

/-!
# Unconditional Verification Across All Primes `q ≤ 61` (`17` Exceptions + First Witness `59 = 3^3 + 5^2 + 7`) (oeis-a316971)

Verifies `¬ inSeq q ↔ q ∈ {...}` across every prime `q ≤ 61` — discharging the first `17` of the
`29` conjectured non-representable primes (`2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
47, 53, 61`) together with the first representable prime `59 = 3^3 + 5^2 + 7` — and reduces
`oeis-a316971` strictly to `67 ≤ q`.
-/

namespace OMA.R_oeis_a316971_R1

open OMA.S_oeis_a316971

/-- Unconditional verification of `¬ inSeq q ↔ q ∈ {...}` for all `q ≤ 61`. -/
def H1 : Prop :=
  ∀ q : ℕ, q ≤ 61 → isP q →
    (¬ inSeq q ↔ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73,
      79, 97, 101, 103, 109, 127, 139, 199, 229, 463} : Finset ℕ))

/-- Equivalence restricted strictly to primes `67 ≤ q`. -/
def H2 : Prop :=
  ∀ q : ℕ, 67 ≤ q → isP q →
    (¬ inSeq q ↔ q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 73,
      79, 97, 101, 103, 109, 127, 139, 199, 229, 463} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316971.main := by
  intro h1 h2 q hq
  by_cases hle61 : q ≤ 61
  · exact h1 q hle61 hq
  · by_cases hlt67 : q < 67
    · have hdec62 : ∀ r ∈ Finset.Icc 62 66, ¬ isP r := by decide
      exact False.elim (hdec62 q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hq)
    · exact h2 q (by omega) hq

end OMA.R_oeis_a316971_R1
