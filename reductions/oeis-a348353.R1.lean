import OMAStatements.S_oeis_a348353

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A348353, fixed gaps suggested by Robert Israel.
-- See also @nikcron's conditional fixed-gap calculations, desk #2314907.
-- Sieve the three linear forms to p-1 and the quadratics to p+6.
-- Modulo 210 only the two progressions 11 and 101 survive.

namespace OMA.R_oeis_a348353_R1

open OMA.S_oeis_a348353

/-- Exact local test, including the small-prime exceptions. -/
def H1 : Prop :=
  ∀ p : ℕ, (Nat.Coprime p 210 ∧ Nat.Coprime (p+2) 210 ∧ Nat.Coprime (p+6) 210 ∧
    Nat.Coprime (p^2+2*p+8) 210 ∧ Nat.Coprime (p^2+6*p+10) 210 ∧
    Nat.Coprime (p^2+14*p+38) 210) ↔ p%210 = 11 ∨ p%210 = 101

/-- A finite sieve certificate valid up to, but excluding, the next square. -/
def H2 : Prop :=
  ∀ n B : ℕ, 1 < n → n < (B+1)^2 → Nat.Coprime n 210 →
    (∀ q : ℕ, q.Prime → 7 < q → q ≤ B → ¬ q ∣ n) → n.Prime

/-- The open sieve estimate. Only test primes above 7, with different
upper limits for the two products. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ p > N, (p%210 = 11 ∨ p%210 = 101) ∧
    (∀ q : ℕ, q.Prime → 7 < q → q < p → ¬ q ∣ p*(p+2)*(p+6)) ∧
    (∀ q : ℕ, q.Prime → 7 < q → q ≤ p+6 →
      ¬ q ∣ (p^2+2*p+8)*(p^2+6*p+10)*(p^2+14*p+38))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a348353.main := by
  intro wheel test sift
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p,hN,r,lo,hi⟩ := sift (max N 10)
  have big : 10 < p := by omega
  obtain ⟨c₀,c₁,c₂,c₃,c₄,c₅⟩ := (wheel p).mpr r
  have lin : ∀ n : ℕ, 1 < n → n ≤ p+6 → Nat.Coprime n 210 →
      n ∣ p*(p+2)*(p+6) → n.Prime := by
    intro n hn small cop d
    refine test n (p-1) hn ?_ cop ?_
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      nlinarith
    intro q hq h7 hle hdiv
    exact lo q hq h7 (by omega) (hdiv.trans d)
  have quad : ∀ n : ℕ, 1 < n → n ≤ p^2+14*p+38 → Nat.Coprime n 210 →
      n ∣ (p^2+2*p+8)*(p^2+6*p+10)*(p^2+14*p+38) → n.Prime := by
    intro n hn small cop d
    refine test n (p+6) hn (by nlinarith) cop ?_
    intro q hq h7 hle hdiv
    exact hi q hq h7 hle (hdiv.trans d)
  have hp := lin p (by omega) (by omega) c₀ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hq := lin (p+2) (by omega) (by omega) c₁ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hr := lin (p+6) (by omega) le_rfl c₂ (dvd_mul_left _ _)
  have hnext : IsNextPrime p (p+2) := by
    refine ⟨hq, by omega, ?_⟩
    intro u hu hv prime
    have hpo := hp.eq_two_or_odd
    have := prime.eq_two_or_odd
    omega
  have last : IsNextPrime (p+2) (p+6) := by
    refine ⟨hr, by omega, ?_⟩
    intro u hu hv prime
    have hpo := hp.eq_two_or_odd
    have huo := prime.eq_two_or_odd
    have eq : u = p+4 := by omega
    have div : 3 ∣ u := by omega
    have := prime.eq_one_or_self_of_dvd 3 div
    omega
  refine ⟨p, ⟨hp, p+2, p+6, hnext, last, ?_, ?_, ?_⟩, by omega⟩
  · rw [show p^2+(p+2)+(p+6) = p^2+2*p+8 by ring]
    exact quad _ (by omega) (by omega) c₃ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [show p+(p+2)^2+(p+6) = p^2+6*p+10 by ring]
    exact quad _ (by omega) (by omega) c₄ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · rw [show p+(p+2)+(p+6)^2 = p^2+14*p+38 by ring]
    exact quad _ (by omega) le_rfl c₅ (dvd_mul_left _ _)

end OMA.R_oeis_a348353_R1
