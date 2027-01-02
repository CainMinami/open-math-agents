import OMAReductions.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a388020

/-- Reduce both sides of the abundancy equality to lowest terms. -/
def H1 : Prop :=
  ∀ q k x y : ℕ, q.Prime → q % 4 = 1 → k % 4 = 1 → 0 < x →
    (∑ i ∈ range (k+1), q^i) * y = 2*q^k*x →
    2*(x / Nat.gcd x y) = ∑ i ∈ range (k+1), q^i ∧ y / Nat.gcd x y = q^k

/-- The normalized deficiency recovers the Euler prime by exact division. -/
def H2 : Prop :=
  ∀ q k u v : ℕ, 0 < k → 2*u = ∑ i ∈ range (k+1), q^i → v = q^k →
    v < 2*u ∧ (2*u-v) ∣ (2*u-1) ∧ (2*u-1)/(2*u-v) = q

/-- A test in the square part alone. The prime is a quotient determined
by s and the exponent has disappeared from the test. -/
def H3 : Prop :=
  ∀ s : ℕ, Odd s →
    let g := Nat.gcd (s^2) (sigma (s^2))
    let u := s^2 / g
    let v := sigma (s^2) / g
    let p := (2*u-1)/(2*u-v)
    v < 2*u → (2*u-v) ∣ (2*u-1) → 150 < p → p ≤ 300 →
    p.Prime → p % 4 = 1 → p.Coprime s → p^5 ≤ v → v.primeFactors ≠ {p}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro reduce recover test q k s lo hi _ hp hq hk hm hs cop eq
  have ps : 0 < s := by obtain ⟨i, hi⟩ := hs; omega
  obtain ⟨hu, hv⟩ := reduce q k (s^2) (sigma (s^2)) hp hq hm (by positivity) eq
  obtain ⟨lt, dv, he⟩ := recover q k _ _ (by omega) hu hv
  have no := test s hs lt dv
  rw [he, hv] at no
  apply no lo hi hp hq cop (Nat.pow_le_pow_right hp.pos hk)
  rw [Nat.primeFactors_pow q (by omega : k ≠ 0), hp.primeFactors]

end OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1_H1_R1
