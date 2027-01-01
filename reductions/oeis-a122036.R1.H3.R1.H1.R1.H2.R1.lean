import OMAReductions.R_oeis_a122036_R1_H3_R1_H1_R1

/-!
For small support the abundancy bound and the least prime determine a
short list of possible initial prime pairs. The four-prime case then
has a fixed excess of two, independent of all exponents. Larger supports
must pass coprimality, parity and cardinality tests simultaneously.
-/

namespace OMA.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1

open ArithmeticFunction

/-- Classify any failure of the test using the small prime factors of m. -/
def H1 : Prop :=
  ∀ m : ℕ, let s := sigma 1 m
           let d := 2*m - s
           let p := 2*(s/d/2)+1
           let r := s % p
           p.Prime → 3 ≤ p → p^2 ≤ m → p < m.minFac → p ≤ d →
             p*d < 2*m → 2 ≤ r → ordCompl[p] (s+(p-1)*r) = 2*m-p*d →
             (∃ q r s t i j k : ℕ, (q = 5 ∨ q = 7) ∧ q < r ∧ r < s ∧
                r.Prime ∧ s.Prime ∧ 0 < t ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧
                sigma 1 (3^t) * sigma 1 (q^i) * sigma 1 (r^j) * sigma 1 (s^k) =
                  2 * (3^t * q^i * r^j * s^k) + 2) ∨
             (4 ≤ m.primeFactors.card ∧ m.Coprime s ∧
              (p = 3 ∨ 6 ≤ m.primeFactors.card) ∧
              (p = 3 → ∀ q : ℕ, q.Prime → q%3 = 2 → Even (m.factorization q)))

/-- Exclude excess two for the surviving four-prime supports. -/
def H2 : Prop :=
  ∀ q r s t i j k : ℕ, (q = 5 ∨ q = 7) → q < r → r < s →
    r.Prime → s.Prime → 0 < t → 0 < i → 0 < j → 0 < k →
    sigma 1 (3^t) * sigma 1 (q^i) * sigma 1 (r^j) * sigma 1 (s^k) ≠
      2 * (3^t * q^i * r^j * s^k) + 2

/-- The remaining coprime, large-support cofactors. -/
def H3 : Prop :=
  ∀ m : ℕ, let s := sigma 1 m
           let d := 2*m - s
           let p := 2*(s/d/2)+1
           let r := s % p
           p.Prime → 3 ≤ p → p^2 ≤ m → p < m.minFac → p ≤ d →
             p*d < 2*m → 2 ≤ r → 4 ≤ m.primeFactors.card → m.Coprime s →
             (p = 3 ∨ 6 ≤ m.primeFactors.card) →
             (p = 3 → ∀ q : ℕ, q.Prime → q%3 = 2 → Even (m.factorization q)) →
             ordCompl[p] (s+(p-1)*r) ≠ 2*m-p*d

theorem main : H1 → H2 → H3 → OMA.R_oeis_a122036_R1_H3_R1_H1_R1.H2 := by
  intro classify small large m s d p r hp h3 hsq hmin hd hl hr he
  rcases classify m hp h3 hsq hmin hd hl hr he with
    ⟨q,u,v,t,i,j,k,hq,hu,hv,pu,pv,ht,hi,hj,hk,eq⟩ | ⟨hc,co,fac,ev⟩
  · exact small q u v t i j k hq hu hv pu pv ht hi hj hk eq
  · exact large m hp h3 hsq hmin hd hl hr hc co fac ev he

end OMA.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1
