import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly
-- Parent step by @seanm27lol. For the limit argument and computational
-- precedents see I. Shnoudi, On the Almost Perfect Number Conjecture,
-- sections 11.7-11.8, https://doi.org/10.5281/zenodo.23674490.
-- No external search is used as a proof here.
open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1_H2_R1

/- An approximation statement about odd squares, independent of the target
   equation. Order the 2k events p and p^v for the exact powers p^v || m.
   D i is the product before event i. In the normalized divisor sum use
   1 before opening p, p/(p-1) until closing it, then its exact factor.
   The numerator stays odd. Each factor changes by at most 2/x i from
   its exact value, and the other factors are at most 2. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    let k := m.primeFactors.card
    let K := k * 2^k
    ∃ D : ℕ → ℕ, D 0 = 1 ∧ m ≤ D (2*k) ∧
      ∀ i < 2*k, ∃ x A B : ℕ,
        D (i+1) = x * D i ∧ x ≤ m ∧ B ≤ D i ∧ A % 2 = 1 ∧
        x * A * m ≤ x * B * σ 1 m + K * B * m ∧
        x * B * σ 1 m ≤ x * A * m + K * B * m

-- A finite search over three support sizes. The global ceiling need
-- not be enumerated. Partial Euler products give much sharper cutoffs.
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    let k := m.primeFactors.card
    4 ≤ k → k ≤ 6 → m ≤ (3*(k*2^k)+1)^(2^(2*k)) →
    (∀ p ∈ m.primeFactors, 4 ≤ p) →
    1 + 3 * σ 1 m ≠ 4 * m

-- A complete square component in the first period. The two equations
-- eliminate the divisor sum of the whole number. Factoring 4*p²*u-1
-- against p²+p+1 gives the two complementary gcds when u is a square.
def H3 : Prop :=
  ∀ p u : ℕ, p.Prime → 4 ≤ p → Nat.Coprime (p^2) u →
    Odd (p^2*u) → IsSquare (p^2*u) →
    let k := (p^2*u).primeFactors.card
    7 ≤ k → p^2*u ≤ (3*(k*2^k)+1)^(2^(2*k)) →
    (∀ q ∈ (p^2*u).primeFactors, 4 ≤ q) →
    u < (p^2+p+1)^2 →
    ∀ D : ℤ, 4*(u : ℤ) = p + D*((p : ℤ)^2+p+1) →
      3*(σ 1 u : ℤ) + 1 ≠ D*(p : ℤ)^2+p

-- The complementary case includes numbers with no exact square component.
def H4 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → IsSquare m →
    let k := m.primeFactors.card
    7 ≤ k → m ≤ (3*(k*2^k)+1)^(2^(2*k)) →
    3 * (∑ p ∈ m.primeFactors, m / p) < m →
    m < 4 * (∑ p ∈ m.primeFactors, m / p) →
    (∀ p ∈ m.primeFactors, 4 ≤ p) →
    (∃ p ∈ m.primeFactors, p < k * 4) →
    (∀ p u : ℕ, p.Prime → m = p^2*u → Nat.Coprime (p^2) u →
      (p^2+p+1)^2 ≤ u) →
    1 + 3 * σ 1 m ≠ 4 * m

lemma event_bound (m s K x A B : ℕ) (hm : 1 < m)
    (he : 1 + 3*s = 4*m) (hx : x ≤ m) (ha : A % 2 = 1)
    (hl : x*A*m ≤ x*B*s + K*B*m) (hr : x*B*s ≤ x*A*m + K*B*m) :
    x ≤ (3*K+1)*B := by
  have he' := congrArg (fun t : ℕ => x*B*t) he
  have h := Nat.mul_le_mul_right B hx
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  rcases (show 3*A+1 ≤ 4*B ∨ 4*B+1 ≤ 3*A by omega) with h₁ | h₂
  · linarith only [Nat.mul_le_mul_left (x*m) h₁, he', hr, h]
  · linarith only [Nat.mul_le_mul_left (x*m) h₂, he', hl, h, Nat.zero_le (x*B)]

lemma ceiling_of_events (m s k K : ℕ) (hm : 1 < m) (he : 1+3*s = 4*m)
    (D : ℕ → ℕ) (h0 : D 0 = 1) (hend : m ≤ D (2*k))
    (steps : ∀ i < 2*k, ∃ x A B : ℕ,
        D (i+1) = x * D i ∧ x ≤ m ∧ B ≤ D i ∧ A % 2 = 1 ∧
        x*A*m ≤ x*B*s + K*B*m ∧ x*B*s ≤ x*A*m + K*B*m) :
    m ≤ (3*K+1)^(2^(2*k)) := by
  let C := 3*K+1
  have aux : ∀ i ≤ 2*k, C * D i ≤ C^(2^i) := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      obtain ⟨x,A,B,hd,hx,hb,ha,hl,hr⟩ := steps i hi
      have hxb : x ≤ C * D i :=
        (event_bound m s K x A B hm he hx ha hl hr).trans (Nat.mul_le_mul_left C hb)
      have hprev := ih (by omega)
      rw [hd, pow_succ 2 i, pow_mul, sq]
      calc
        C * (x * D i) = x * (C * D i) := by ring
        _ ≤ _ := Nat.mul_le_mul (hxb.trans hprev) hprev
  exact hend.trans ((show D (2*k) ≤ C * D (2*k) by
    simpa using Nat.mul_le_mul_right (D (2*k)) (show 1 ≤ C by unfold C; omega)).trans
      (aux _ le_rfl))

lemma local_equations (p u s : ℕ)
    (he : 1 + 3*((p^2+p+1)*s) = 4*(p^2*u)) :
    ∃ D : ℤ, 4*(u : ℤ) = p + D*((p : ℤ)^2+p+1) ∧
      3*(s : ℤ) + 1 = D*(p : ℤ)^2+p := by
  have h : 1 + 3*(((p : ℤ)^2+p+1)*s) = 4*((p : ℤ)^2*u) := by
    exact_mod_cast he
  refine ⟨4*(u : ℤ)*(1-p)+p*3*s, ?_, ?_⟩
  · linear_combination -(p : ℤ) * h
  · linear_combination (1-(p : ℤ)) * h

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro approx small first rest m ho hm hs hk
  dsimp only
  intro lo hi primes tiny he
  change 1 + 3 * σ 1 m = 4 * m at he
  obtain ⟨D,h0,hend,steps⟩ := approx m ho hm hs
  have cap := ceiling_of_events m (σ 1 m) m.primeFactors.card
    (m.primeFactors.card * 2^m.primeFactors.card) hm he D h0 hend steps
  by_cases few : m.primeFactors.card ≤ 6
  · exact small m ho hm hs hk few cap primes he
  have many : 7 ≤ m.primeFactors.card := by omega
  refine rest m ho hm hs many cap lo hi primes tiny ?_ he
  intro p u hp hmu hc
  by_contra h
  have hp4 : 4 ≤ p := primes p (Nat.mem_primeFactors.mpr
    ⟨hp, hmu.symm ▸ (show p ∣ p^2*u from dvd_mul_of_dvd_left
      (dvd_pow_self p (by decide : 2 ≠ 0)) u), by omega⟩)
  subst m
  have hsigma : σ 1 (p^2) = p^2+p+1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    norm_num [Finset.sum_range_succ]
    ring
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hsigma] at he
  obtain ⟨d,hd,hd'⟩ := local_equations p u (σ 1 u) he
  exact first p u hp hp4 hc ho hs many cap primes (lt_of_not_ge h) d hd hd'

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1_H2_R1

