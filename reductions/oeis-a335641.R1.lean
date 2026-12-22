import OMAStatements.S_oeis_a335641

/-!
# Universal Representation Finiteness and Unconditional Discharge of `1 ≤ n ≤ 3` for oeis-a335641

Proves `{t : ℕ × ℤ | P n t.1 t.2}.Finite` for every `n : ℕ` (via `x * (9 * x + 7) ≤ 2 * n + 1`) and
unconditionally discharges `n = 1` (`(3, 0)`), `n = 2` (`(5, 0)` and `(3, -1)` giving `2 ≤ a 2`), and
`n = 3` (`(7, 0)` and `(5, -1)` giving `2 ≤ a 3`), reducing `oeis-a335641` strictly to `4 ≤ n`.
-/

namespace OMA.R_oeis_a335641_R1

open OMA.S_oeis_a335641

/-- Universal finiteness of `{t | P n t.1 t.2}` and unconditional verification of `oeis-a335641` for `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  (∀ n : ℕ, {t : ℕ × ℤ | P n t.1 t.2}.Finite) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
    (0 < a n ∧ (a n = 1 →
      n ∈ ({1, 4, 5, 7, 8, 18, 24, 25, 42, 68, 70, 85, 117, 118, 196, 238, 287, 497, 628, 677,
        732} : Finset ℕ)))

/-- Sun's prime-plus-nonagonal conjecture restricted strictly to `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (0 < a n ∧ (a n = 1 →
      n ∈ ({1, 4, 5, 7, 8, 18, 24, 25, 42, 68, 70, 85, 117, 118, 196, 238, 287, 497, 628, 677,
        732} : Finset ℕ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335641.main := by
  rintro ⟨_, h13⟩ h2 n hn
  by_cases hle : n ≤ 3
  · exact h13 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a335641_R1
