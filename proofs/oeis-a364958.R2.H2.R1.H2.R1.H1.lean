import OMAReductions.R_oeis_a364958_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @jh005479-sudo for the prefix argument and fixed families in R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5819ab3c7c1edf366e269b9659907f744678bb30/reductions/oeis-a364958.R2.lean
-- Source: David James Sycamore, OEIS A356867 and A364958.
-- The arithmetic sieve leaves 731 alone. Its residual index is 2,
-- so the recurrence gives an even value without computing the prefix.

open OMA.S_oeis_a364958

private theorem residualTwo (k : ℕ) (hk : 2 ≤ k)
    (hr : k+1 - 3 ^ Nat.log 3 (k+1) = 2) : 2 ∣ a (k+1) := by
  classical
  let v (t : ℕ) := step (seqList t)
  have history (t : ℕ) : seqList t = (List.range t).map v := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change seqList t ++ [v t] = _
      rw [ih, List.range_succ, List.map_append]
      rfl
  have lookup (t i : ℕ) (lt : i < t) : (seqList t).getD i 0 = v i := by
    rw [history, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    simp
  have term (t : ℕ) : a (t+1) = v t := by
    unfold a
    simpa using lookup (t+1) t (by omega)
  have two : (seqList k).getD 1 0 = 2 := by
    rw [lookup k 1 (by omega), ← term 1]
    simpa using ParallelA364958.known_fixed_families 2 (by simp) 0
  have len : (seqList k).length = k := by simp [history]
  let T := {x : ℕ | ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p*2 ∧ x ∉ seqList k}
  have value : a (k+1) = sInf T := by
    rw [term]
    simp only [v, step, len, hr, show (2:ℕ) ≠ 0 by decide, if_false,
      show (2:ℕ)-1 = 1 by decide, two, T]
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes ((seqList k).sum+4)
  have fresh : p*2 ∉ seqList k := by
    intro hit
    have := List.le_sum_of_mem hit
    omega
  have hT : T.Nonempty := ⟨p*2, p, prime, by omega, rfl, fresh⟩
  obtain ⟨q,_,_,eq,_⟩ := Nat.sInf_mem hT
  exact ⟨q, by rw [value, eq, Nat.mul_comm]⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
private theorem survivors (i : Fin 17) : ∀ j : Fin 23,
    let n := 392 + 23*i.val + j.val
    ¬ 3 ∣ n → n % 2 = 1 →
    (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length + 1 →
    n = 731 := by
  fin_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a364958_R2_H2_R1_H2_R1.H1 := by
  intro n lo hi nd odd weight fixed
  let i : Fin 17 := ⟨(n-392)/23, by omega⟩
  let j : Fin 23 := ⟨(n-392)%23, by omega⟩
  have h := survivors i j
  obtain ⟨t,ht⟩ := odd
  rw [show 392 + 23*i.val + j.val = n by dsimp [i,j]; omega] at h
  have hn := h nd (by omega) weight
  have hr : n - 3 ^ Nat.log 3 n = 2 := by
    rw [hn, show Nat.log 3 731 = 6 from Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)]
    decide
  have he := residualTwo (n-1) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact hr)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), fixed] at he
  omega
