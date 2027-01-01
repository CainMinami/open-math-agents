import OMAStatements.S_oeis_a160845_c2

open OMA.S_oeis_a160845_c2

private theorem periodic (k d : ℕ) : height k (d+12) = height k d := by
  unfold height
  apply Finset.sum_congr rfl
  intro i hi
  have h : i < 4 := Finset.mem_range.mp hi
  have e : Nat.gcd (d+12) (i+1) = Nat.gcd d (i+1) := by
    interval_cases i
    · exact Nat.gcd_add_mul_left_left 1 d 12
    · exact Nat.gcd_add_mul_left_left 2 d 6
    · exact Nat.gcd_add_mul_left_left 3 d 4
    · exact Nat.gcd_add_mul_left_left 4 d 3
  simp only [e]

private def prefixSum (k n : ℕ) := ∑ j ∈ Finset.range n, height k (j+1)

private theorem shift (k n : ℕ) :
    prefixSum k (n+12) = prefixSum k n + prefixSum k 12 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    change prefixSum k ((n+12)+1) = prefixSum k (n+1) + _
    unfold prefixSum at *
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n),
      show n+12+1 = n+1+12 by omega, periodic]
    ring

private def delta (x : ℕ) := pairsAt 1 x - pairsAt 2 x

private theorem deltaShift (x : ℕ) :
    delta (x+24) = delta x + (2 * prefixSum 1 12 - prefixSum 2 12) := by
  unfold delta pairsAt
  change prefixSum 1 ((x+24)/1) - prefixSum 2 ((x+24)/2) =
    prefixSum 1 (x/1) - prefixSum 2 (x/2) + _
  rw [show (x+24)/1 = x/1+12+12 by omega, show (x+24)/2 = x/2+12 by omega,
    shift, shift, shift 2]
  ring

private theorem balance (k : ℕ) :
    delta (k+9) + delta (k+2) = delta (k+6) + delta (k+5) := by
  by_cases h : k < 24
  · have small : ∀ i : Fin 24, delta (i.val+9) + delta (i.val+2) =
        delta (i.val+6) + delta (i.val+5) := by decide +kernel
    exact small ⟨k,h⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j+24 := ⟨k-24, by omega⟩
  have ih := balance j
  rw [show j+24+9 = j+9+24 by omega, show j+24+2 = j+2+24 by omega,
    show j+24+6 = j+6+24 by omega, show j+24+5 = j+5+24 by omega,
    deltaShift, deltaShift, deltaShift, deltaShift]
  omega
termination_by k
decreasing_by omega

private theorem step (x : ℕ) (hx : 2 ≤ x) :
    sequence (x+1) = sequence x + 1 + 2 * delta x := by
  unfold OMA.S_oeis_a160845_c2.sequence delta
  rw [Finset.sum_range_succ, if_pos (show 2 ≤ x+1 by omega), if_pos hx]
  push_cast
  ring

private theorem recurrence (k : ℕ) :
    sequence (k+10) = sequence (k+9) + sequence (k+7) - sequence (k+5) -
      sequence (k+3) + sequence (k+2) := by
  have a := step (k+9) (by omega)
  have b := step (k+6) (by omega)
  have c := step (k+5) (by omega)
  have d := step (k+2) (by omega)
  have e := balance k
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b c d
  linear_combination a - b - c + d + 2 * e

theorem OMA.solution : type_of% @OMA.S_oeis_a160845_c2.main := by
  refine ⟨?_, recurrence⟩
  intro n
  by_cases h : n < 10
  · have small : ∀ i : Fin 10, lag 0 i - lag 1 i - lag 3 i + lag 5 i +
        lag 7 i - lag 8 i = numerator i := by decide +kernel
    exact small ⟨n,h⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k+10 := ⟨n-10, by omega⟩
  have e := recurrence k
  simp (disch := omega) only [lag, numerator, if_pos, if_neg]
  change sequence (k+10) - sequence (k+9) - sequence (k+7) + sequence (k+5) + sequence (k+3) - sequence (k+2) = 0
  linear_combination e
