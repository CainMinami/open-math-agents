import OMAReductions.R_oeis_a260946_R3
import Mathlib

/-! Restricting the finite triangle check by a list of small cubic residues. -/
namespace OMA.R_oeis_a260946_R3_H1_R1

/-- A finite list of prime-divisor tests certifies the full order. -/
def H1 : Prop :=
  ∀ p v : ℕ, p.Prime → ¬p ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ p-1 → (v : ZMod p)^((p-1)/q) ≠ 1) →
    IsPrimitiveRoot (v : ZMod p) (p-1)

/-- Vanishing of the test on every shape forces it at seven additional primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → 3 ∣ p-1 →
    (∀ m n : ℕ, 0 < n → n < m → m^2+n^2 ≤ 85 →
      ((2*m*n*(m-n)*(m+n)*(m^2+n^2) : ℕ) : ZMod p)^((p-1)/3) = 1) →
    ∀ r : ℕ, ((0 < r ∧ r < 17) ∨ r = 17 ∨ r = 29 ∨ r = 37 ∨ r = 41 ∨ r = 53 ∨ r = 61 ∨ r = 73) →
      (r : ZMod p)^((p-1)/3) = 1

/-- Search for dilations only below the cutoff and at primes passing every test. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → p < 2^37 →
    (p < 2^29 ∨ (3 ∣ p-1 ∧ ∀ r : ℕ,
      ((0 < r ∧ r < 17) ∨ r = 17 ∨ r = 29 ∨ r = 37 ∨ r = 41 ∨ r = 53 ∨ r = 61 ∨ r = 73) →
      (r : ZMod p)^((p-1)/3) = 1)) →
    ∃ m n t : ℕ, 0 < n ∧ n < m ∧ 0 < t ∧ t*(m^2+n^2) < p ∧
      let v := 2*m*n*(m-n)*(m+n)*(m^2+n^2)*t^3
      ¬p ∣ v ∧ ∀ q : ℕ, q.Prime → q ∣ p-1 → (v : ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a260946_R3.H1 := by
  intro certify detect search p hp h31 hh
  by_cases done : 2^29 ≤ p ∧ ∃ m n : ℕ, 0 < n ∧ n < m ∧ m^2+n^2 ≤ 85 ∧
      (¬3 ∣ p-1 ∨ ((2*m*n*(m-n)*(m+n)*(m^2+n^2) : ℕ) : ZMod p)^((p-1)/3) ≠ 1)
  · exact Or.inr done
  left
  have test := search p hp h31 hh
  have witness : ∃ m n t : ℕ, 0 < n ∧ n < m ∧ 0 < t ∧ t*(m^2+n^2) < p ∧
      let v := 2*m*n*(m-n)*(m+n)*(m^2+n^2)*t^3
      ¬p ∣ v ∧ ∀ q : ℕ, q.Prime → q ∣ p-1 → (v : ZMod p)^((p-1)/q) ≠ 1 := by
    apply test
    by_cases h : p < 2^29
    · exact Or.inl h
    have hd : 3 ∣ p-1 := by
      by_contra no
      exact done ⟨le_of_not_gt h, 2, 1, by decide, by decide, by decide, Or.inl no⟩
    refine Or.inr ⟨hd, detect p hp h31 hd ?_⟩
    intro m n hn hm hs
    by_contra bad
    exact done ⟨le_of_not_gt h, m, n, hn, hm, hs, Or.inr bad⟩
  obtain ⟨m, n, t, hn, hm, ht, hs, nonzero, powers⟩ := witness
  exact OMA.R_oeis_a260946_R3.make_triangle hn hm ht hs (certify p _ hp nonzero powers)

end OMA.R_oeis_a260946_R3_H1_R1
