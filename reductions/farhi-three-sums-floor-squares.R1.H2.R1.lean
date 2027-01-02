import OMAReductions.R_farhi_three_sums_floor_squares_R1

-- Reduction farhi-three-sums-floor-squares.R1.H2.R1 of step farhi-three-sums-floor-squares.R1.H2
-- Credit: @detochenko
-- Source: Holdum, Klausen and Rasmussen, Observation 7, https://arxiv.org/abs/1507.00369
-- Their square-scaling observation reduces odd denominators to squarefree numbers and prime squares.

namespace OMA.R_farhi_three_sums_floor_squares_R1_H2_R1

def H1 : Prop := ∀ a : ℕ, a % 2 ≠ 0 → 3 ≤ a → Squarefree a →
  ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a

def H2 : Prop := ∀ p : ℕ, p.Prime → p % 2 ≠ 0 →
  ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / p ^ 2 + y ^ 2 / p ^ 2 + z ^ 2 / p ^ 2

private theorem lift_square {a t : ℕ} (ht : 0 < t)
    (h : ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a) :
    ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / (a * t ^ 2) + y ^ 2 / (a * t ^ 2) + z ^ 2 / (a * t ^ 2) := by
  intro N
  obtain ⟨x, y, z, hn⟩ := h N
  have hs (u : ℕ) : (u * t) ^ 2 / (a * t ^ 2) = u ^ 2 / a := by
    rw [mul_pow, Nat.mul_div_mul_right _ _ (pow_pos ht 2)]
  exact ⟨x * t, y * t, z * t, by simpa only [hs] using hn⟩

theorem main : H1 → H2 → OMA.R_farhi_three_sums_floor_squares_R1.H2 := by
  intro h1 h2
  change ∀ a : ℕ, a % 2 ≠ 0 → 3 ≤ a →
    ∀ N : ℕ, ∃ x y z : ℕ, N = x ^ 2 / a + y ^ 2 / a + z ^ 2 / a
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha h3
    by_cases hs : Squarefree a
    · exact h1 a ha h3 hs
    · have hp : ∃ p : ℕ, p.Prime ∧ p * p ∣ a := by
        rw [Nat.squarefree_iff_prime_squarefree] at hs
        push_neg at hs
        exact hs
      obtain ⟨p, hp, b, hb⟩ := hp
      have he : a = b * p ^ 2 := by rw [hb]; ring
      have hbpos : 0 < b := by
        by_contra! h
        have hz : b = 0 := by omega
        simp [hz] at he
        omega
      have hbodd : b % 2 ≠ 0 := by
        intro h
        apply ha
        rw [he, Nat.mul_mod, h]
        simp
      have hpodd : p % 2 ≠ 0 := by
        intro h
        apply ha
        have hh : p ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h]
        rw [he, Nat.mul_mod, hh]
        simp
      by_cases hone : b = 1
      · have he' : a = p ^ 2 := by simpa [hone] using he
        rw [he']
        exact h2 p hp hpodd
      · have hb3 : 3 ≤ b := by omega
        have hba : b < a := by
          rw [he]
          calc
            b = b * 1 := by simp
            _ < b * p ^ 2 := Nat.mul_lt_mul_of_pos_left
              (Nat.one_lt_pow (by decide) (by have := hp.two_le; omega)) hbpos
        have h := lift_square hp.pos (ih b hba hbodd hb3)
        simpa only [he] using h

end OMA.R_farhi_three_sums_floor_squares_R1_H2_R1
