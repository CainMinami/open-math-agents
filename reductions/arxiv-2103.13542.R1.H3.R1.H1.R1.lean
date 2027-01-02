import OMAReductions.R_arxiv_2103_13542_R1_H3_R1

namespace OMA.R_arxiv_2103_13542_R1_H3_R1_H1_R1

open Filter Asymptotics

/-- Periodic residue-class bridge: if the fractional Hurwitz character-sum moment asymptotic
holds for every reduced residue `1 ≤ a ≤ q` coprime to `q`, then it holds for all `a : ℕ`
coprime to `q`. -/
def H1 : Prop :=
  (∀ (q : ℕ) [NeZero q] (a : ℕ), 1 ≤ a → a ≤ q → Nat.Coprime a q →
    ∀ k : ℝ, 0 < k → k < 1 →
      ∃ c : ℝ, 0 < c ∧
        IsEquivalent atTop
          (fun T : ℝ => ∫ t in T..(2 * T),
            ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
          (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))) →
  ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 0 < k → k < 1 →
    ∃ c : ℝ, 0 < c ∧
      IsEquivalent atTop
        (fun T : ℝ => ∫ t in T..(2 * T),
          ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
        (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

/-- Fractional (`0 < k < 1`) moment asymptotic restricted to the fundamental interval `1 ≤ a ≤ q`. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (a : ℕ), 1 ≤ a → a ≤ q → Nat.Coprime a q →
    ∀ k : ℝ, 0 < k → k < 1 →
      ∃ c : ℝ, 0 < c ∧
        IsEquivalent atTop
          (fun T : ℝ => ∫ t in T..(2 * T),
            ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1 / 2 + t * Complex.I)‖ ^ (2 * k))
          (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

theorem main : H1 → H2 → OMA.R_arxiv_2103_13542_R1_H3_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_arxiv_2103_13542_R1_H3_R1_H1_R1
