import OMAReductions.R_OeisA109908_conjecture_R1_H3_R1

/-!
Structural split of `OeisA109908.conjecture.R1.H3.R1.H2` on the next offsets `u = t - j`, `j = 3..6`.

For `u = t - j` the prime is `p = t (t + 1) - u (u + 1) - 1 = 2 j t - j^2 + j - 1`, that is
`6t - 7, 8t - 13, 10t - 21, 12t - 31` for `j = 3, 4, 5, 6`. `H1` is the case where one of these is
prime, proved below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_OeisA109908_conjecture_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, 160 < t → ¬ (2 * t - 1).Prime → ¬ (4 * t - 3).Prime →
    ((6 * t - 7).Prime ∨ (8 * t - 13).Prime ∨ (10 * t - 21).Prime ∨ (12 * t - 31).Prime) →
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1)

def H2 : Prop :=
  ∀ t : ℕ, 160 < t → ¬ (2 * t - 1).Prime → ¬ (4 * t - 3).Prime →
    ¬ (6 * t - 7).Prime → ¬ (8 * t - 13).Prime → ¬ (10 * t - 21).Prime → ¬ (12 * t - 31).Prime →
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1)

theorem H1_holds : H1 := by
  intro t ht _ _ h
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 6 := ⟨t - 6, by omega⟩
  rcases h with h | h | h | h
  · refine ⟨s + 3, _, by omega, h, ?_⟩
    rw [show 6 * (s + 6) - 7 = 6 * s + 29 by omega]; ring
  · refine ⟨s + 2, _, by omega, h, ?_⟩
    rw [show 8 * (s + 6) - 13 = 8 * s + 35 by omega]; ring
  · refine ⟨s + 1, _, by omega, h, ?_⟩
    rw [show 10 * (s + 6) - 21 = 10 * s + 39 by omega]; ring
  · refine ⟨s, _, by omega, h, ?_⟩
    rw [show 12 * (s + 6) - 31 = 12 * s + 41 by omega]; ring

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 t ht ha hb
  by_cases c3 : (6 * t - 7).Prime
  · exact h1 t ht ha hb (Or.inl c3)
  by_cases c4 : (8 * t - 13).Prime
  · exact h1 t ht ha hb (Or.inr (Or.inl c4))
  by_cases c5 : (10 * t - 21).Prime
  · exact h1 t ht ha hb (Or.inr (Or.inr (Or.inl c5)))
  by_cases c6 : (12 * t - 31).Prime
  · exact h1 t ht ha hb (Or.inr (Or.inr (Or.inr c6)))
  exact h2 t ht ha hb c3 c4 c5 c6

end OMA.R_OeisA109908_conjecture_R1_H3_R1_H2_R1
