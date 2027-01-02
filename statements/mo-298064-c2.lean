-- corrects: mo-298064
import Mathlib

/-!
# Trace of symmetric matrices of fixed rank over finite fields of odd characteristic (m ≥ 2)

Source: https://mathoverflow.net/questions/298064
Credit: @con123-gif, @yhay81

The parent statement `mo-298064` left `m` unrestricted and was refuted in 20 lines via the
degenerate `1 × 1` case `m = 1, t = 1` over `ZMod 2`, where trace `0` forces the zero matrix.
This statement excludes `m = 1` and characteristic `2` by requiring `2 ≤ m`, `1 ≤ t ≤ m`, and
`ringChar F ≠ 2`, and states the resulting inequality `|S_a(t, m)| ≤ |S_0(t, m)|` for nonzero `a`.

Not covered: the case `t ≥ 2` or fields with `-1` a square.
-/

namespace OMA.S_mo_298064_c2

/-- The matrices called `S_a(t, m)` in the source. -/
def traceRankFamily (F : Type) [Field F] (m t : ℕ) (a : F) :=
  {M : Matrix (Fin m) (Fin m) F // M.IsSymm ∧ M.rank = t ∧ M.trace = a}

theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (m t : ℕ) (a : F),
      ringChar F ≠ 2 → 2 ≤ m → 1 ≤ t → t ≤ m → a ≠ 0 →
      Nat.card (traceRankFamily F m t a) ≤
        Nat.card (traceRankFamily F m t 0) := by
  sorry

end OMA.S_mo_298064_c2
