import OMAReductions.R_oeis_a088254_R2

/-!
Separate prime powers from primes by controlling the higher powers in
intervals of length K near K^8. Linear powers have large gaps. For the
cubic use a determinant for square values, coefficient comparison for
cubes, and gaps for the remaining exponents. The analytic input still
needed is a lower bound of order greater than K^7 log K on a sequence
of dyadic intervals for the simultaneous prime-power support.
-/

namespace OMA.R_oeis_a088254_R2_H1_R1

open Finset

/-- Four square values in one short interval would force four collinear
points on the cubic curve. -/
def H1 : Prop :=
  ∀ K a b c L : ℕ, 1000 ≤ K → a ≤ K → b ≤ K → c ≤ K → K^8 ≤ L →
    ∀ T : Finset ℕ, T ⊆ Icc L (L+K) →
      (∀ n ∈ T, ∃ u : ℕ, u^2 = (n^3+a*n^2+b*n+c)) → T.card ≤ 3

/-- Cubes force a translated cube polynomial. The other powers have
gaps larger than the variation of the corresponding polynomial. -/
def H2 : Prop :=
  ∀ K h a b c L : ℕ, 1000 ≤ K → a ≤ K → b ≤ K → c ≤ K → K^8 ≤ L →
    (∀ z : ℤ, z^3 + a*z^2 + b*z + c ≠ 0) →
    ∀ i e : ℕ, 2 ≤ e → (i < 2 ∨ 3 ≤ e) →
      ∀ T : Finset ℕ, T ⊆ Icc L (L+K) →
        (∀ n ∈ T, ∃ u : ℕ, u^e = (if i = 0 then n else if i = 1 then n+h else (n^3+a*n^2+b*n+c))) → T.card ≤ 1

/-- Count exceptional inputs by the polynomial, the exponent, and the
short interval containing the input. -/
def H3 : Prop :=
  ∀ K h a b c : ℕ, 1000 ≤ K →
    (∀ L : ℕ, K^8 ≤ L → ∀ i e : ℕ, 2 ≤ e →
      ∀ T : Finset ℕ, T ⊆ Icc L (L+K) →
        (∀ n ∈ T, ∃ u : ℕ, u^e = (if i = 0 then n else if i = 1 then n+h else (n^3+a*n^2+b*n+c))) → T.card ≤ 3) →
    ∀ S : Finset ℕ, S ⊆ Icc (K^8) (2*K^8) →
    (∀ n ∈ S, IsPrimePow n ∧ IsPrimePow (n+h) ∧ IsPrimePow ((n^3+a*n^2+b*n+c))) →
    (9 * (Nat.log 2 ((2*K^8)^3+a*(2*K^8)^2+b*(2*K^8)+c+h) + 1) * (2*K^7+1)) < S.card →
      ∃ n ∈ S, n.Prime ∧ (n+h).Prime ∧ ((n^3+a*n^2+b*n+c)).Prime

/-- A lower bound for simultaneous prime-power values on arbitrarily
large dyadic intervals. -/
def H4 : Prop :=
  ∀ h a b c : ℕ, 0 < h →
    (∀ z : ℤ, z^3 + a*z^2 + b*z + c ≠ 0) →
    (∀ l : ℕ, l.Prime → ∃ n : ℕ, ¬ l ∣ n*(n+h)*((n^3+a*n^2+b*n+c))) →
    ∀ B : ℕ, ∃ K : ℕ, B ≤ K ∧ ∃ S : Finset ℕ, S ⊆ Icc (K^8) (2*K^8) ∧
      (∀ n ∈ S, IsPrimePow n ∧ IsPrimePow (n+h) ∧ IsPrimePow ((n^3+a*n^2+b*n+c))) ∧
      (9 * (Nat.log 2 ((2*K^8)^3+a*(2*K^8)^2+b*(2*K^8)+c+h) + 1) * (2*K^7+1)) < S.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088254_R2.H1 := by
  intro squares other count lower h a b c hh root localCond
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨K,big,S,sub,hS,card⟩ := lower h a b c hh root localCond (1000+B+a+b+c)
  have hk : 1000 ≤ K := by omega
  have ha : a ≤ K := by omega
  have hb : b ≤ K := by omega
  have hc : c ≤ K := by omega
  have bound : ∀ L : ℕ, K^8 ≤ L → ∀ i e : ℕ, 2 ≤ e →
      ∀ T : Finset ℕ, T ⊆ Icc L (L+K) →
        (∀ n ∈ T, ∃ u : ℕ, u^e = (if i = 0 then n else if i = 1 then n+h else (n^3+a*n^2+b*n+c))) → T.card ≤ 3 := by
    intro L hL i e he T hT hit
    by_cases alt : i < 2 ∨ 3 ≤ e
    · exact le_trans (other K h a b c L hk ha hb hc hL root i e he alt T hT hit) (by decide)
    have e2 : e = 2 := by omega
    apply squares K a b c L hk ha hb hc hL T hT
    simpa only [if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 1),e2] using hit
  obtain ⟨n,mem,ok⟩ := count K h a b c hk bound S sub hS card
  have ge := (mem_Icc.mp (sub mem)).1
  have le : K ≤ K^8 := by simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by decide : 1 ≤ 8)
  exact ⟨n,ok,by omega⟩

end OMA.R_oeis_a088254_R2_H1_R1
