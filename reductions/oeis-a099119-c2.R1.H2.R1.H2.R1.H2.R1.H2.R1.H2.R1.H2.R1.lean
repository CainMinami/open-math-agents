import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits the tail oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (m > 39) at m = 40. For m = 40 the only proper
-- divisors r with two distinct primes are 10 and 20: H1 and H2 say there is no solution at all for them (each is
-- a finite computation, split further in its own reductions). H3 is the tail m > 40 and keeps the open content.

namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- m = 40, r = 10: no solution. -/
def H1 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 20: no solution. -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    x ^ 2 = 4 * 20 * c + 1 → False

/-- The tail m > 40 of oeis-a099119-c2.R1.H2 (proper divisors r with two distinct primes). -/
def H3 : Prop :=
  ∀ m r c x : ℕ, 40 < m → r ∣ m → r < m →
    c ∣ (m-1).factorial → Nat.Coprime r ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ r) →
    x ^ 2 = 4 * r * c + 1 → 2 * r ∣ x - 1 ∨ 2 * r ∣ x + 1

theorem no_two : ∀ m r a : ℕ, r.Prime → m = r ^ a →
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m := by
  rintro m r a hr rfl ⟨p, q, hp, hq, hpq, hd⟩
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp
    (hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p q) hd))
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp
    (hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q p) hd))
  exact hpq (h1.trans h2.symm)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 m r c x hm hr hrm hc hcop hpq hx
  rcases (show m = 40 ∨ 40 < m by omega) with rfl | hm40
  · exfalso
    interval_cases r
    · norm_num at hr
    · exact absurd hpq (no_two 1 2 0 (by norm_num) (by norm_num))
    · exact absurd hpq (no_two 2 2 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact absurd hpq (no_two 4 2 2 (by norm_num) (by norm_num))
    · exact absurd hpq (no_two 5 5 1 (by norm_num) (by norm_num))
    · norm_num at hr
    · norm_num at hr
    · exact absurd hpq (no_two 8 2 3 (by norm_num) (by norm_num))
    · norm_num at hr
    · exact h1 c x hc hcop hx
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · exact h2 c x hc hcop hx
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  · exact h3 m r c x hm40 hr hrm hc hcop hpq hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
