import OMAReductions.R_oeis_a238733_R1_H1_R1
import Mathlib

/-!
Split by the size of the modulus.

`H1`: `n ≤ 4m`. The hypothesis then says that no prime lies in `(n - 2m, n)`, which contains
`(n/2, n)`. Bertrand's postulate gives a prime there, so `H1` holds vacuously; it is proved below
as `H1_holds`.

`H2`: `4m < n`, the remaining moduli. Here the window `(n - 4m, n - 3m]` (the value `3` of
`(q-1)(q-3)/8` at `q = 7`) and the later windows all lie inside `(0, n)`.
-/

namespace OMA.R_oeis_a238733_R1_H1_R1_H2_R1

/-- Large moduli: the prime-free gap below `n` would contradict Bertrand's postulate. -/
def H1 : Prop := ∀ m n : ℕ, m%2 = 0 → 2 < m → 400000 < n → n ≤ 4*m →
  (∀ p : ℕ, p.Prime → p < n → 2*m ≤ n-p) →
  ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧ (n-p)/m = (q-1)*(q-3)/8

/-- The remaining moduli. -/
def H2 : Prop := ∀ m n : ℕ, m%2 = 0 → 2 < m → 400000 < n → 4*m < n →
  (∀ p : ℕ, p.Prime → p < n → 2*m ≤ n-p) →
  ∃ p q : ℕ, p.Prime ∧ p < n ∧ q.Prime ∧ Odd q ∧ (n-p)/m = (q-1)*(q-3)/8

theorem H1_holds : H1 := by
  intro m n _ _ hn hm hgap
  exfalso
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hpn : p < n := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : p ≠ n := by
        rintro rfl
        have := (Nat.Prime.even_iff hp).mp ⟨k, hk⟩
        omega
      omega
    · omega
  have := hgap p hp hpn
  omega

theorem main : H1 → H2 → OMA.R_oeis_a238733_R1_H1_R1.H2 := by
  intro h1 h2 m n he hm hn hgap
  by_cases h : n ≤ 4*m
  · exact h1 m n he hm hn h hgap
  · exact h2 m n he hm hn (by omega) hgap

end OMA.R_oeis_a238733_R1_H1_R1_H2_R1
