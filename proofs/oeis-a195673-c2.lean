import OMAStatements.S_oeis_a195673_c2

namespace OMA.S_oeis_a195673_c2

private theorem step (n k : ℕ) :
    sCoeff (n+2) k = sCoeff (n+1) k - (if 2 ≤ k then sCoeff n (k-2) else 0) := by
  match k with
  | 0 => simp [sCoeff]
  | 1 => simp [sCoeff]
  | k+2 =>
    simp only [sCoeff, show 2 ≤ k+2 by omega, if_true, Nat.add_sub_cancel,
      show (k+2)%2 = k%2 by omega, show (k+2)/2 = k/2+1 by omega]
    split
    · by_cases h : k/2 ≤ n
      · rw [show n+2-(k/2+1) = n-k/2+1 by omega,
            show n+1-(k/2+1) = n-k/2 by omega, Nat.choose_succ_succ, pow_succ]
        push_cast
        ring
      · rw [Nat.choose_eq_zero_of_lt (show n+2-(k/2+1) < k/2+1 by omega),
            Nat.choose_eq_zero_of_lt (show n+1-(k/2+1) < k/2+1 by omega),
            Nat.choose_eq_zero_of_lt (show n-k/2 < k/2 by omega)]
        simp
    · simp

private theorem diff (p q : ℤ) (n : ℕ) : ∀ k,
    T (p+1) (q+1) n k - T p q n k = sCoeff n k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k
    cases k with
    | zero => simp [T, sCoeff]
    | succ k =>
      simp only [T, sCoeff, Nat.succ_ne_zero, if_false, sub_self]
      split
      · rw [Nat.choose_eq_zero_of_lt (show 0-(k+1)/2 < (k+1)/2 by omega)]; simp
      · rfl
  | one =>
    intro k
    cases k with
    | zero => simp [T, sCoeff]
    | succ k =>
      simp only [T, sCoeff, Nat.succ_ne_zero, if_false, sub_self]
      split
      · rw [Nat.choose_eq_zero_of_lt (show 1-(k+1)/2 < (k+1)/2 by omega)]; simp
      · rfl
  | more n ih ih' =>
    intro k
    rw [T, T, step]
    have a : T (p+1) (q+1) (n+1) k - T p q (n+1) k = sCoeff (n+1) k := by
      exact ih' k
    split
    · linarith [ih (k-2)]
    · linarith

end OMA.S_oeis_a195673_c2

open OMA.S_oeis_a195673_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a195673_c2.main := by
  intro p q n
  unfold poly S
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [← sub_mul, ← map_sub, diff p q n k]
