import OMAReductions.R_oeis_a093489_R1
import Mathlib

/-!
A factor with no interfering prime sends every balanced pair to a distinct
balanced pair. Strong induction therefore leaves just numbers in which every
proper factorization above the base range has a small interfering prime.
-/

open OMA.S_oeis_a093489
namespace OMA.R_oeis_a093489_R1_H1_R1

def H1 : Prop :=
  ∀ m k : ℕ, 3 < m → 1 < k →
    (∀ q : ℕ, q.Prime → q ∣ k → q = m ∨ 2*m ≤ q) →
    a m ≤ a (m*k)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ m k : ℕ, n = m*k → 3 < m → 1 < k →
      ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ m ∧ q < 2*m) →
    a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a093489_R1.H1 := by
  intro hs hd n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : ∀ m k : ℕ, n = m*k → 3 < m → 1 < k →
        ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ q ≠ m ∧ q < 2*m
    · exact hd n hn h
    push Not at h
    obtain ⟨m,k,rfl,hm,hk,hr⟩ := h
    have hm' : a m ≠ 0 := by
      by_cases hl : m ≤ 1000
      · exact OMA.R_oeis_a093489_R1.base m hm hl
      · exact ih m (by nlinarith) (by omega)
    have hh := hs m k hm hk (by
      intro q hp hq
      exact or_iff_not_imp_left.mpr (hr q hp hq))
    omega

end OMA.R_oeis_a093489_R1_H1_R1
