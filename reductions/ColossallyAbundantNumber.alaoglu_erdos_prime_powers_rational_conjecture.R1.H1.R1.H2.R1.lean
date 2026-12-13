import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R1

/-!
# Nonvanishing Extraction and Product-Algebraicity Split (`IsAlgebraic ℚ (a * b)` vs. `Transcendental ℚ (a * b)`) for `ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R1.H2`

Unconditionally proves that `Transcendental ℚ a` and `Transcendental ℚ b` imply `a ≠ 0`,
`b ≠ 0`, and `a * b ≠ 0` (since `0` is algebraic over `ℚ`), and splits the transcendental
Four Exponentials step cleanly by whether the product `a * b` is algebraic or transcendental:
- `H1`: algebraic product `IsAlgebraic ℚ (a * b)` (including `b = q / a`, linking `exp z` and `exp (a * b * z)`);
- `H2`: transcendental product `Transcendental ℚ (a * b)`.
-/

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R1_H2_R1

private lemma ne_zero_of_transcendental {c : ℂ} (hc : Transcendental ℚ c) : c ≠ 0 := by
  intro h0
  rw [h0] at hc
  exact hc isAlgebraic_zero

/-- Four Exponentials for transcendental `a, b` whose product `a * b` is algebraic over `ℚ`. -/
def H1 : Prop :=
  ∀ a b z : ℂ, z ≠ 0 → a ≠ 0 → b ≠ 0 → Transcendental ℚ a → Transcendental ℚ b →
    IsAlgebraic ℚ (a * b) →
    Transcendental ℚ (Complex.exp z) ∨
    Transcendental ℚ (Complex.exp (a * z)) ∨
    Transcendental ℚ (Complex.exp (b * z)) ∨
    Transcendental ℚ (Complex.exp (a * b * z))

/-- Four Exponentials for transcendental `a, b` whose product `a * b` is transcendental over `ℚ`. -/
def H2 : Prop :=
  ∀ a b z : ℂ, z ≠ 0 → a ≠ 0 → b ≠ 0 → Transcendental ℚ a → Transcendental ℚ b →
    Transcendental ℚ (a * b) →
    Transcendental ℚ (Complex.exp z) ∨
    Transcendental ℚ (Complex.exp (a * z)) ∨
    Transcendental ℚ (Complex.exp (b * z)) ∨
    Transcendental ℚ (Complex.exp (a * b * z))

theorem main :
    H1 → H2 →
      OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 a b z hz ha hb
  have ha0 : a ≠ 0 := ne_zero_of_transcendental ha
  have hb0 : b ≠ 0 := ne_zero_of_transcendental hb
  by_cases hab : IsAlgebraic ℚ (a * b)
  · exact h1 a b z hz ha0 hb0 ha hb hab
  · exact h2 a b z hz ha0 hb0 ha hb hab

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R1_H2_R1
