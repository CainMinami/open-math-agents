import OMAReductions.R_oeis_a350120_R1

-- Reduction oeis-a350120.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A350120
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e01f58d14bfbd8b570a07085c3bec8426ea7856d/reductions/oeis-a350120.R1.lean
-- Uses @para1lel's quotient_shift from that reduction.

/-!
On k = r + 7^(a+1) t the quotient is A t² + B t + D, where
A = 147·7^a, B = 7(6r+3) and D = (3r(r+1)+1)/7^a.
The discriminant is always -147. Since a is even, A is 147
times a square. This removes r, a and the exact divisibility
conditions from the remaining conjecture on prime values.
-/

namespace OMA.R_oeis_a350120_R1_H1_R1

open Polynomial

/-- Exact divisibility removes the only possible common prime
other than 2 and 3, and the hexagonal number avoids both. -/
def H1 : Prop :=
  ∀ a r D : ℕ, 3 * r * (r + 1) + 1 = 7 ^ a * D →
    ¬ 7 ^ (a + 1) ∣ 3 * r * (r + 1) + 1 →
    Nat.Coprime D (2 * (147 * 7 ^ a))

/-- Three test values suffice by taking the second difference. -/
def H2 : Prop :=
  ∀ A B D : ℕ, Nat.Coprime D (2 * A) →
    ∀ p : ℕ, p.Prime → ∃ t : Fin 3, ¬ p ∣ A * t.val ^ 2 + B * t.val + D

/-- Negative discriminant rules out a rational root. -/
def H3 : Prop :=
  ∀ A B D : ℕ, 0 < A → B ^ 2 + 147 = 4 * A * D →
    Irreducible (C (A : ℚ) * X ^ 2 + C (B : ℚ) * X + C (D : ℚ) : ℚ[X])

/-- The outstanding prime-value conjecture, restricted to discriminant
-147 and leading coefficient 147 times a square. -/
def H4 : Prop :=
  ∀ A B D : ℕ, 0 < A → (∃ w : ℕ, A = 147 * w ^ 2) →
    B ^ 2 + 147 = 4 * A * D →
    Irreducible (C (A : ℚ) * X ^ 2 + C (B : ℚ) * X + C (D : ℚ) : ℚ[X]) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ A * t ^ 2 + B * t + D) →
    ∃ t : ℕ, (A * t ^ 2 + B * t + D).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350120_R1.H1 := by
  intro hcop htest hirr hprime a _ heven r hr hd hexact
  let A := 147 * 7 ^ a
  let B := 7 * (6 * r + 3)
  let D := (3 * r * (r + 1) + 1) / 7 ^ a
  have hA : 0 < A := by unfold A; positivity
  have hs : ∃ w : ℕ, A = 147 * w ^ 2 := by
    obtain ⟨b, hb⟩ := heven
    exact ⟨7 ^ b, by unfold A; rw [hb, pow_add, pow_two]⟩
  have heq : 3 * r * (r + 1) + 1 = 7 ^ a * D := (Nat.mul_div_cancel' hd).symm
  have discr : B ^ 2 + 147 = 4 * A * D := by
    calc
      _ = 588 * (3 * r * (r + 1) + 1) := by unfold B; ring
      _ = _ := by rw [heq]; unfold A; ring
  have hloc : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ¬ p ∣ A * t ^ 2 + B * t + D := by
    intro p hp
    obtain ⟨t, ht⟩ := htest A B D (hcop a r D heq hexact) p hp
    exact ⟨t.val, ht⟩
  obtain ⟨t, ht⟩ := hprime A B D hA hs discr (hirr A B D hA discr) hloc
  refine ⟨r + (7 ^ a * 7) * t, by omega, ?_, ?_⟩
  · rw [pow_succ]
    exact Nat.add_mul_mod_self_left _ _ _
  · have h := OMA.R_oeis_a350120_R1.quotient_shift (r := r) (u := 7) (t := t)
      (by positivity : 0 < (7 : ℕ) ^ a) hd
    have q : (3 * (r + 7 ^ a * 7 * t) * (r + 7 ^ a * 7 * t + 1) + 1) / 7 ^ a =
        A * t ^ 2 + B * t + D := by
      exact h.trans (by unfold A B D; ring)
    rwa [q]

end OMA.R_oeis_a350120_R1_H1_R1
