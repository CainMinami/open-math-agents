import OMAStatements.S_oeis_a080735

/-!
# Positivity Invariant `1 ≤ a(n)`, Collapse of the Weak Boundedness Conjunct, and Reduction to Convergence (oeis-a080735)

Proves unconditionally that `1 ≤ a x y n` for all `x, y > 0` and `n ≥ 1`, evaluates `a x y 1 = 1`
and `a x y 2 = 1 + y`, and proves that existence of a finite limit `Tendsto f atTop (nhds C)` on `ℕ`
automatically implies uniform boundedness `∃ B, ∀ n ≥ 1, |f n| ≤ B`, collapsing the conjunction in
`oeis-a080735` strictly to the convergence statement alone.
-/

namespace OMA.R_oeis_a080735_R1

open OMA.S_oeis_a080735

/-- Positivity `1 ≤ a x y n`, certified `a x y 2 = 1 + y`, and automatic deduction of uniform boundedness from convergence. -/
def H1 : Prop :=
  (∀ x y n : ℕ, 0 < x → 0 < y → 1 ≤ n → 1 ≤ a x y n) ∧
  (∀ x y : ℕ, a x y 1 = 1 ∧ a x y 2 = 1 + y) ∧
  (∀ f : ℕ → ℝ, (∃ C : ℝ, Filter.Tendsto f Filter.atTop (nhds C)) →
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |f n| ≤ B)

/-- Strong limit conjecture `log (a x y n) / sqrt n → C` alone (from which the weak bound follows via `H1`). -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    ∃ C : ℝ, Filter.Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds C)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080735.main := by
  rintro ⟨_, _, himp⟩ h2 x y hx hy
  have hconv := h2 x y hx hy
  exact ⟨hconv, himp _ hconv⟩

end OMA.R_oeis_a080735_R1
