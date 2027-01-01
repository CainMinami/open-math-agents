import FormalConjectures.ErdosProblems.«158»

/-!
# Reduction for Erdős Problem 158

We split infinite `B₂[2]` sets `A ⊆ ℕ` cleanly along the Sidon (`B₂[1]`) boundary:
* `H1`: infinite Sidon sets (`IsSidon A`, solved by Erdős–Sárközy–Sós),
* `H2`: genuinely non-Sidon infinite `B₂[2]` sets (`¬ IsSidon A`).
We also unconditionally record nonnegativity of the normalized counting terms.
-/

namespace OMA.R_Erdos158_erdos_158_R3

open Filter

private lemma term_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ ((A ∩ Set.Iio N).ncard : ℝ) * (N : ℝ) ^ (- 1 / 2 : ℝ) := by
  positivity

def H1 : Prop :=
  ∀ A : Set ℕ, A.Infinite → IsSidon A →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0

def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    liminf (fun N : ℕ => (A ∩ Set.Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0

theorem main : H1 → H2 → type_of% @Erdos158.erdos_158 := by
  intro h1 h2 A hinf hb2
  have _ := fun N => term_nonneg A N
  by_cases hsid : IsSidon A
  · exact h1 A hinf hsid
  · exact h2 A hinf hb2 hsid

end OMA.R_Erdos158_erdos_158_R3
