import OMAReductions.R_mo_344265_R1

namespace OMA.R_mo_344265_R1_H2_R1

open Filter OMA.S_mo_344265

/-- For positive rational `z ∈ (0, 1)`, nonpositive real parts or consistent nonzero imaginary
signs in `(a, b)` preclude convergence to `1 / π`. -/
def H1 : Prop :=
  ∀ (s : ℕ) (a b : ℂ) (z : ℚ),
    (s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) →
    ((0 : ℚ) < z ∧
      ((b.re ≤ 0 ∧ a.re ≤ 0) ∨
       (0 ≤ b.im ∧ 0 ≤ a.im ∧ (b.im ≠ 0 ∨ a.im ≠ 0)) ∨
       (b.im ≤ 0 ∧ a.im ≤ 0 ∧ (b.im ≠ 0 ∨ a.im ≠ 0)))) →
      ¬ Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b z n)
          atTop (nhds (1 / (Real.pi : ℂ)))

/-- Remaining convergent nonzero rational core outside the positive-`z` sign-obstruction cone. -/
def H2 : Prop :=
  ∀ (s : ℕ) (a b : ℂ) (z : ℚ),
    (s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 6) → IsAlgebraic ℚ a → IsAlgebraic ℚ b → b ≠ 0 →
      (-1 : ℚ) ≤ z → z < 1 → z ≠ 0 →
      ¬ ((0 : ℚ) < z ∧
          ((b.re ≤ 0 ∧ a.re ≤ 0) ∨
           (0 ≤ b.im ∧ 0 ≤ a.im ∧ (b.im ≠ 0 ∨ a.im ≠ 0)) ∨
           (b.im ≤ 0 ∧ a.im ≤ 0 ∧ (b.im ≠ 0 ∨ a.im ≠ 0)))) →
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, summand s a b z n)
        atTop (nhds (1 / (Real.pi : ℂ))) →
          ∃ q : ℚ, (q : ℂ) = a / b

theorem main : H1 → H2 → OMA.R_mo_344265_R1.H2 := by
  intro h1 h2 s a b z hs ha hb hb0 hz_ge hz_lt hz0 hconv
  by_cases hobs : (0 : ℚ) < z ∧
      ((b.re ≤ 0 ∧ a.re ≤ 0) ∨
       (0 ≤ b.im ∧ 0 ≤ a.im ∧ (b.im ≠ 0 ∨ a.im ≠ 0)) ∨
       (b.im ≤ 0 ∧ a.im ≤ 0 ∧ (b.im ≠ 0 ∨ a.im ≠ 0)))
  · exact False.elim (h1 s a b z hs hobs hconv)
  · exact h2 s a b z hs ha hb hb0 hz_ge hz_lt hz0 hobs hconv

end OMA.R_mo_344265_R1_H2_R1
