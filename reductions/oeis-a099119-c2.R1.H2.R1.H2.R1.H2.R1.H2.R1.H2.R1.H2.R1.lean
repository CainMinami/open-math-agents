import OMAReductions.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Nocitule
-- AI-generated with Claude Code (claude-opus-5-5).
-- Splits the tail oeis-a099119-c2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (m > 39) at m = 40. For m = 40 the only proper
-- divisors r with two distinct primes are 10 and 20. Each of those is cut into seven finite chunks by the exponent
-- of 3 in c (H1..H7 for r = 10, H8..H14 for r = 20), each settled by a finite computation in its own step proof.
-- H15 is the tail m > 40 and keeps the open content.

namespace OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- m = 40, r = 10: no solution with 3^0 ∣ c and ¬ 3^3 ∣ c. -/
def H1 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 0 ∣ c → ¬ 3 ^ 3 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^3 ∣ c and ¬ 3^6 ∣ c. -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 3 ∣ c → ¬ 3 ^ 6 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^6 ∣ c and ¬ 3^9 ∣ c. -/
def H3 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 6 ∣ c → ¬ 3 ^ 9 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^9 ∣ c and ¬ 3^12 ∣ c. -/
def H4 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 9 ∣ c → ¬ 3 ^ 12 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^12 ∣ c and ¬ 3^15 ∣ c. -/
def H5 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 12 ∣ c → ¬ 3 ^ 15 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^15 ∣ c and ¬ 3^18 ∣ c. -/
def H6 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 15 ∣ c → ¬ 3 ^ 18 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 10: no solution with 3^18 ∣ c and ¬ 3^19 ∣ c. -/
def H7 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 10 ((40-1).factorial / c) →
    3 ^ 18 ∣ c → ¬ 3 ^ 19 ∣ c → x ^ 2 = 4 * 10 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^0 ∣ c and ¬ 3^3 ∣ c. -/
def H8 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 0 ∣ c → ¬ 3 ^ 3 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^3 ∣ c and ¬ 3^6 ∣ c. -/
def H9 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 3 ∣ c → ¬ 3 ^ 6 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^6 ∣ c and ¬ 3^9 ∣ c. -/
def H10 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 6 ∣ c → ¬ 3 ^ 9 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^9 ∣ c and ¬ 3^12 ∣ c. -/
def H11 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 9 ∣ c → ¬ 3 ^ 12 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^12 ∣ c and ¬ 3^15 ∣ c. -/
def H12 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 12 ∣ c → ¬ 3 ^ 15 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^15 ∣ c and ¬ 3^18 ∣ c. -/
def H13 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 15 ∣ c → ¬ 3 ^ 18 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- m = 40, r = 20: no solution with 3^18 ∣ c and ¬ 3^19 ∣ c. -/
def H14 : Prop :=
  ∀ c x : ℕ, c ∣ (40-1).factorial → Nat.Coprime 20 ((40-1).factorial / c) →
    3 ^ 18 ∣ c → ¬ 3 ^ 19 ∣ c → x ^ 2 = 4 * 20 * c + 1 → False

/-- The tail m > 40 of oeis-a099119-c2.R1.H2 (proper divisors r with two distinct primes). -/
def H15 : Prop :=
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

theorem not_dvd19 : ¬ 3 ^ 19 ∣ (40-1).factorial := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → H5 → H6 → H7 → H8 → H9 → H10 → H11 → H12 → H13 → H14 → H15 → OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 m r c x hm hr hrm hc hcop hpq hx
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
    · by_cases hd0 : 3 ^ 3 ∣ c
      swap
      · exact h1 c x hc hcop (by norm_num) hd0 hx
      by_cases hd1 : 3 ^ 6 ∣ c
      swap
      · exact h2 c x hc hcop hd0 hd1 hx
      by_cases hd2 : 3 ^ 9 ∣ c
      swap
      · exact h3 c x hc hcop hd1 hd2 hx
      by_cases hd3 : 3 ^ 12 ∣ c
      swap
      · exact h4 c x hc hcop hd2 hd3 hx
      by_cases hd4 : 3 ^ 15 ∣ c
      swap
      · exact h5 c x hc hcop hd3 hd4 hx
      by_cases hd5 : 3 ^ 18 ∣ c
      swap
      · exact h6 c x hc hcop hd4 hd5 hx
      exact h7 c x hc hcop hd5 (fun h => not_dvd19 (dvd_trans h hc)) hx
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · by_cases hd0 : 3 ^ 3 ∣ c
      swap
      · exact h8 c x hc hcop (by norm_num) hd0 hx
      by_cases hd1 : 3 ^ 6 ∣ c
      swap
      · exact h9 c x hc hcop hd0 hd1 hx
      by_cases hd2 : 3 ^ 9 ∣ c
      swap
      · exact h10 c x hc hcop hd1 hd2 hx
      by_cases hd3 : 3 ^ 12 ∣ c
      swap
      · exact h11 c x hc hcop hd2 hd3 hx
      by_cases hd4 : 3 ^ 15 ∣ c
      swap
      · exact h12 c x hc hcop hd3 hd4 hx
      by_cases hd5 : 3 ^ 18 ∣ c
      swap
      · exact h13 c x hc hcop hd4 hd5 hx
      exact h14 c x hc hcop hd5 (fun h => not_dvd19 (dvd_trans h hc)) hx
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
  · exact h15 m r c x hm40 hr hrm hc hcop hpq hx

end OMA.R_oeis_a099119_c2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
