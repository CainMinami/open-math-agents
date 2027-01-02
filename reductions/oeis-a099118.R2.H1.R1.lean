import OMAReductions.R_oeis_a099118_R2

/-!
# Semiprime collisions and a divisor test for squares

At a semiprime candidate the critical exponents are explicit in
terms of the factorials of the individual primes. Removing those
two full prime powers leaves a complementary factorial divisor.
A collision forces a square with prescribed signs of its root at
the two prime powers. For a given pair this leaves only a finite
divisor test, with no range of neighboring arguments to search.
-/
namespace OMA.R_oeis_a099118_R2_H1_R1

def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  ((p*q-1).factorial.factorization p + 1) = q.factorial.factorization p + q

def H2 : Prop := ∀ n P Q M : ℕ, 0 < n → 0 < M → P ∣ n → Q ∣ n+1 →
  n*(n+1) ∣ M →
  ∃ z ∈ (M / (P*Q)).divisors,
    let D := 4*(P*Q)*z + 1
    (Nat.sqrt D)^2 = D ∧ 2*P ∣ Nat.sqrt D - 1 ∧ 2*Q ∣ Nat.sqrt D + 1

def H3 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  let P := p^(q.factorial.factorization p + q)
  let Q := q^(p.factorial.factorization q + p)
  ∀ z ∈ ((p*q).factorial / (P*Q)).divisors,
    let D := 4*(P*Q)*z + 1
    (Nat.sqrt D)^2 = D → 2*P ∣ Nat.sqrt D - 1 → ¬ 2*Q ∣ Nat.sqrt D + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a099118_R2.H1 := by
  intro h₁ h₂ h₃ n m p q hn hp hq hne hm _ hd hP hQ
  subst m
  rw [h₁ p q hp hq hne] at hP
  rw [mul_comm p q,h₁ q p hq hp hne.symm] at hQ
  obtain ⟨z,hz,hD,hl,hr⟩ := h₂ n _ _ _ hn (Nat.factorial_pos (p*q)) hP hQ hd
  exact h₃ p q hp hq hne z hz hD hl hr

end OMA.R_oeis_a099118_R2_H1_R1
