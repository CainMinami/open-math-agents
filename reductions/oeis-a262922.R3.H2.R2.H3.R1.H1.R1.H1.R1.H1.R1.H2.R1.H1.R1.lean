import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A dichotomy for the even comparison word

Call a change from division at n to addition at n+2t a return.
H1 shows that if returns stop, every sufficiently late even step
divides. A single later division at an odd step then propagates
throughout its class. It forces a uniform linear deficit along
the entire odd subsequence by repeated halving. Dirichlet's theorem
also excludes divisions in all odd classes coprime to 2t.

H2 asks for growth at some arbitrarily late returns if they persist.
H3 excludes a tail with the three constraints obtained from H1.
Neither remaining condition involves periodicity of the comparison word.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a262922

def H1 : Prop :=
  ∀ R u t N : ℕ, 0 < u → 0 < t →
    (∀ k ≥ N, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 ∨
      sequence R u (2*k+1+2*t) ≤ sequence R u (2*k+1)) →
    (∀ M ≥ N, ∃ k ≥ M, 3 ≤ (sequence R u (2*k+1)).gcd (2*k+3)) →
    (∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+2*t)).gcd (n+2*t+2) = 1) ∨
    (∃ K : ℕ, (∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) ≠ 1) ∧
      (∀ k ≥ K, Nat.Coprime (2*k+3) (2*t) →
        (sequence R u (2*k+1)).gcd (2*k+3) = 1) ∧
      ∀ k ≥ K, k + 2^t * sequence R u (2*k+1) ≤ 2^t * (2*k))

def H2 : Prop :=
  ∀ R u t : ℕ, 150 < R → R ≤ 300 → 0 < u → 3 ≤ t →
    (∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+2*t)).gcd (n+2*t+2) = 1) →
    ∀ M : ℕ, ∃ n ≥ M, (sequence R u n).gcd (n+2) ≠ 1 ∧
      (sequence R u (n+2*t)).gcd (n+2*t+2) = 1 ∧
      sequence R u (n+2*t+1) < sequence R u (n+2*t+1+2*t)

def H3 : Prop :=
  ∀ R u t : ℕ, 150 < R → R ≤ 300 → 0 < u → 3 ≤ t →
    ¬ (∃ K : ℕ, (∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) ≠ 1) ∧
      (∀ k ≥ K, Nat.Coprime (2*k+3) (2*t) →
        (sequence R u (2*k+1)).gcd (2*k+3) = 1) ∧
      ∀ k ≥ K, k + 2^t * sequence R u (2*k+1) ≤ 2^t * (2*k))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro dichotomy growth escape R u T N hr hs _ _ hu hT he hper heven hodd
  obtain ⟨t,ht⟩ := he
  rw [← two_mul] at ht
  subst T
  rcases dichotomy R u t N hu (by omega) heven hodd with h|h
  · obtain ⟨n,hn,hd,ha,hl⟩ := growth R u t hr hs hu (by omega) h N
    have hb := (hper n hn).mpr (Or.inl hd)
    exact hl.not_ge (hb.resolve_left (not_not.mpr ha))
  · exact escape R u t hr hs hu (by omega) h

end OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

