import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A test at prime moduli for consecutive additions

H1 shows that a tail without consecutive additions must add at all
sufficiently large prime moduli p with 3 and R-2 dividing p-1. The
linear upper bound leaves only two possible nonzero multiples of p.
The smaller one forces an illegal addition four steps earlier, and
the larger one forces an illegal addition one step earlier.

H2 is a single-value coprimality criterion on the same progression.
It does not assume that the tail avoids consecutive additions.
-/

namespace OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u N : ℕ, 4 ≤ R → 0 < u →
    (∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 2) ≤ sequence R u (n + 1)) →
    ∃ K : ℕ, ∀ n ≥ K, Nat.Prime (n+2) → R-2 ∣ n+1 → 3 ∣ n+1 →
      (sequence R u n).gcd (n+2) = 1

def H2 : Prop :=
  ∀ R u N : ℕ, 150 < R → R ≤ 300 → 0 < u →
    (∀ M ≥ N, ∃ n ≥ M, Odd (n + 2) ∧ 3 ≤ (sequence R u n).gcd (n + 2)) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2)) →
    ∀ K : ℕ, ∃ n ≥ K, Nat.Prime (n+2) ∧ R-2 ∣ n+1 ∧ 3 ∣ n+1 ∧
      (sequence R u n + (R-1)).gcd (n+3) = 1

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro primes hits R u N hr hs _ hR hu sparse ho he
  obtain ⟨K, hK⟩ := primes R u N hR hu sparse
  obtain ⟨n, hn, hp, hd, ht, hc⟩ := hits R u N hr hs hu ho he (K+N)
  have ha := hK n (by omega) hp hd ht
  have h := (sparse n (by omega)).resolve_left (not_not.mpr ha)
  have ea : sequence R u (n+1) = sequence R u n + (n+2) + R := by
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_pos ha]
  have hb : (sequence R u (n+1)).gcd (n+1+2) = 1 := by
    rw [ea, show sequence R u n + (n+2) + R = sequence R u n + (R-1) + (n+3) by omega,
        show n+1+2 = n+3 by omega, Nat.gcd_add_self_left]
    exact hc
  rw [show n+2 = (n+1)+1 by omega, OMA.S_oeis_a262922.sequence.eq_2 R u (n+1),
      if_pos hb] at h
  omega

end OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

