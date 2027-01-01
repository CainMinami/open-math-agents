import OMAReductions.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1

/-!
For a record gap from P to T, take the first i with P^i below the
power of the i-th prime. If this happens before P itself, the record
property prevents overshooting T, up to a uniform analytic estimate.
The remaining condition is one-sided and involves no prime counts.
-/

open OMA.S_oeis_a246794
namespace OMA.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- A first crossing either supplies the exact count, or forces an
overshoot at distance d from the next prime after the record. -/
def H1 : Prop := ∀ n : ℕ, 154 < n →
    (∃ i : ℕ, 1 ≤ i ∧ i < a005669 n ∧ (prime (a005669 n))^i < (prime i)^(i+1)) →
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ a005669 n - 1 ∧ a182134 (a005669 n - m) = m) ∨
    ∃ y d : ℕ, 100 ≤ y ∧ 300 ≤ d ∧ y ≤ d^2+d ∧
      (y+d)^(Nat.primeCounting y) < y^(Nat.primeCounting y+1)

/-- Exclusion of overshoots using a lower bound on the number of primes. -/
def H2 : Prop := ∀ y d : ℕ, 100 ≤ y → 300 ≤ d → y ≤ d^2+d →
    y^(Nat.primeCounting y+1) ≤ (y+d)^(Nat.primeCounting y)

/-- Some earlier prime reaches the left endpoint in the power comparison. -/
def H3 : Prop := ∀ n : ℕ, 154 < n → n ≤ 304 → Even n →
    ∃ i : ℕ, 1 ≤ i ∧ i < a005669 n ∧ (prime (a005669 n))^i < (prime i)^(i+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn _ hne hev
  rcases h₁ n hn (h₃ n hn hne hev) with good | ⟨y,d,hy,hd,hs,bad⟩
  · exact good
  · exact False.elim (bad.not_ge (h₂ y d hy hd hs))

end OMA.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1
