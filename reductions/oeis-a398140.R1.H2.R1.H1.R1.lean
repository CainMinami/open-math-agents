import OMAReductions.R_oeis_a398140_R1_H2_R1

/-!
# Two simultaneous Pell equations for the four-term smoothness bound

Use the consecutive neighbors from @csjune in oeis-a398140.R1.H2.R1.
Removing square factors from each neighbor gives two squarefree
coefficients with disjoint support. Their product divides the primorial
through 99, and neither doubled coefficient can be a square. Both
equations have the same first coordinate z = 2m+3.
-/

namespace OMA.R_oeis_a398140_R1_H2_R1_H1_R1

/-- Extract a pair of nonsquare Pell parameters from a smooth quartet. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ p : ℕ, p.Prime → p ∣ m*(m+1)*(m+2)*(m+3) → p < 100) →
    ∃ a b u v : ℕ, a*b ∣ primorial 99 ∧ ¬ IsSquare (2*a) ∧ ¬ IsSquare (2*b) ∧
      (∀ p : ℕ, p.Prime → p ∣ u*v → p < 100) ∧
      (2*m+3)^2 = 2*a*(2*u)^2 + 9 ∧ (2*m+3)^2 = 2*b*(2*v)^2 + 1

/-- Bound the shared coordinate for the finite set of coefficient pairs. -/
def H2 : Prop :=
  ∀ a b u v z : ℕ, a*b ∣ primorial 99 → ¬ IsSquare (2*a) → ¬ IsSquare (2*b) →
    (∀ p : ℕ, p.Prime → p ∣ u*v → p < 100) →
    z^2 = 2*a*(2*u)^2 + 9 → z^2 = 2*b*(2*v)^2 + 1 → z ≤ 195051

theorem main : H1 → H2 → OMA.R_oeis_a398140_R1_H2_R1.H1 := by
  intro extract bound m hm smooth
  by_cases h : 2 ≤ m
  · obtain ⟨a,b,u,v,hP,ha,hb,hs,eu,ev⟩ := extract m h smooth
    have := bound a b u v (2*m+3) hP ha hb hs eu ev
    omega
  · omega

end OMA.R_oeis_a398140_R1_H2_R1_H1_R1
